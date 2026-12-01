"""Fresh SMT evidence, strict result parsing, and seeded reachable traces."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import time

from fast_verify import eval_z3, z3_version
from z3_output import single_check_sat_status
from handoff_contracts import a, o, neg, eq, valid, writable


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


class Evidence:
    def __init__(self, root, timeout_ms=30000, seed=0):
        if timeout_ms <= 0 or seed < 0:
            raise ValueError("A positive timeout and nonnegative seed are required")
        self.root = Path(root)
        self.root.mkdir(parents=True, exist_ok=True)
        self.timeout_ms = timeout_ms
        self.seed = seed
        self.version = z3_version()
        self.records = []

    def script(self, declarations, goal):
        return (f"(set-option :timeout {self.timeout_ms})\n"
                f"(set-option :smt.random_seed {self.seed})\n"
                f"{declarations}\n(assert {goal})\n(check-sat)\n")

    def check(self, name, declarations, goal, expected="unsat"):
        script = self.script(declarations, goal)
        path = self.root / f"{name}.smt2"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(script)
        start = time.monotonic()
        raw = eval_z3(script)
        status = single_check_sat_status(raw)
        path.with_suffix(".stdout").write_text(raw)
        rec = {"name": name, "status": status, "expected": expected,
               "passed": status == expected, "source": "solver",
               "query_sha256": sha(script), "query": str(path.relative_to(self.root)),
               "solver_version": self.version, "timeout_ms": self.timeout_ms,
               "seed": self.seed, "seconds": round(time.monotonic() - start, 6)}
        self.records.append(rec)
        return rec

    def reuse(self, name, declarations, goal, reference, gates):
        """Reuse a trusted local solver record, only after fresh producer gates.

        This is not an independently checked SMT proof certificate. Matching
        bytes/settings protect dependencies; fresh bridge proofs establish
        applicability to the changed backend.
        """
        if not gates or not all(r["status"] == "unsat" and r["passed"] for r in gates):
            raise ValueError("Cannot reuse client proof: backend/bridge gates failed or absent")
        script = self.script(declarations, goal)
        path = self.root / reference["query"]
        if (reference["status"] != "unsat" or not reference["passed"]
                or reference["solver_version"] != self.version
                or reference["timeout_ms"] != self.timeout_ms or reference["seed"] != self.seed
                or reference["query_sha256"] != sha(script) or path.read_text() != script):
            raise ValueError("Client theorem context, formula, settings or evidence changed")
        rec = dict(reference, name=name, source="reused_client_theorem", seconds=0.0,
                   reference=reference["name"], solver_calls=0,
                   applicability_gates=[r["name"] for r in gates])
        self.records.append(rec)
        return rec


def substitute(formula, mapping):
    if not mapping:
        return formula
    pattern = re.compile(r"(?<![A-Za-z0-9_])(?:" + "|".join(
        map(re.escape, sorted(mapping, key=len, reverse=True))) + r")(?![A-Za-z0-9_])")
    return pattern.sub(lambda m: mapping[m[0]], formula)


def lift(model, formula, time_index):
    return substitute(formula, {model.v(key, nxt): f"{key}_t{time_index + int(nxt)}"
                                for key in model.keys for nxt in (False, True)})


def macro_goals(before, after):
    """Each pair consumption is two actual old steps with an explicit midpoint.

    The midpoint is constructed, so no existential solver witness is assumed.
    This checks all cores/lines and all unrelated frames without invariants.
    """
    from itertools import combinations
    old, new = dict(before.steps()), dict(after.steps())
    goals = {}
    for line in range(after.k):
        for c, d in combinations(range(after.n), 2):
            label = f"l{line}::dir:accept_ack_pair_c{c}_c{d}"
            midpoint = {key: key for key in before.keys}
            midpoint.update({f"l{line}__{field}_{c}": "false" for field in ("ack", "wait", "share")})
            first = substitute(old[f"l{line}::dir:accept_ack_c{c}"],
                               {key + "_next": val for key, val in midpoint.items()})
            second = substitute(old[f"l{line}::dir:accept_ack_c{d}"], midpoint)
            goals[f"line{line}_pair{c}_{d}_expands_to_old_steps"] = a(new[label], neg(a(first, second)))
    return goals


def parse_sexprs(text):
    """Small strict parser for Z3 scalar get-value output (not general SMT-LIB)."""
    tokens = re.findall(r"\(|\)|[^\s()]+", text)
    stack, top = [], []
    for token in tokens:
        if token == "(":
            value = []
            (stack[-1] if stack else top).append(value)
            stack.append(value)
        elif token == ")":
            if not stack:
                raise ValueError("Unexpected closing parenthesis in Z3 output")
            stack.pop()
        else:
            (stack[-1] if stack else top).append(token)
    if stack:
        raise ValueError("Unclosed Z3 output")
    return top


def scalar(value):
    if value == "true":
        return True
    if value == "false":
        return False
    if isinstance(value, str) and re.fullmatch(r"[0-9]+", value):
        return int(value)
    if isinstance(value, list) and len(value) == 2 and value[0] == "-":
        number = scalar(value[1])
        if type(number) is int:
            return -number
    raise ValueError(f"Unexpected scalar model value: {value!r}")


def read_values(raw, aliases):
    parsed = parse_sexprs(raw)
    if len(parsed) != 2 or parsed[0] != "sat" or not isinstance(parsed[1], list):
        raise ValueError(f"Malformed check-sat/get-value output: {raw[:300]!r}")
    pairs = parsed[1]
    if any(not isinstance(pair, list) or len(pair) != 2 for pair in pairs):
        raise ValueError("Malformed get-value pair")
    if len(pairs) != len(aliases) or [p[0] for p in pairs] != list(aliases):
        raise ValueError("Missing, extra, reordered or duplicate model values")
    return {key: scalar(val) for key, val in pairs}


def read0():
    return ["core0:issue_1_line0", "core0:ask_read_line0", "l0::dir:start_rqR_c0",
            "l0::dir:grant_E_c0", "l0::net:deliver_grS_c0", "l0::dir:accept_gack_c0",
            "core0:complete_read_line0"]


def shared_seed():
    return read0() + ["core1:issue_1_line0", "core1:ask_read_line0", "l0::dir:start_rqR_c1",
                      "l0::net:deliver_recall_E_read_c0", "l0::dir:accept_wb_E_read_c0",
                      "l0::dir:grant_S_c1", "l0::net:deliver_grS_c1", "l0::dir:accept_gack_c1",
                      "core1:complete_read_line0"]


def writer_seed():
    return shared_seed() + ["core2:issue_2_line0", "core2:ask_write_line0", "l0::dir:start_rqW_c2"]


def seeds(edit):
    """Reachable scenario prefixes, not prewritten violating suffixes."""
    if edit in ("batch_ack", "early_ack", "early_grant"):
        return writer_seed()
    if edit == "early_release":
        return shared_seed()[:-3]  # shared grant in flight, before its delivery
    if edit == "drop_dirty":
        return read0() + ["core0:issue_2_line0", "core0:complete_store_line0",
                          "core1:issue_2_line0", "core1:ask_write_line0", "l0::dir:start_rqW_c1",
                          "l0::net:deliver_recall_to_I_from_2_write_c0"]
    raise ValueError(edit)


def permission_bad(m):
    return o(*(a(writable(m.pl(line, "mode", c)), valid(m.pl(line, "mode", d)))
               for line in range(m.k) for c in range(m.n) for d in range(m.n) if c != d))


def find_trace(m, evidence, name, prefix, target, *, transition_target=False,
               changed_labels=(), max_suffix=4, fixed_suffix=None):
    """BMC from Init + a documented seed, then search ALL actual transitions.

    No old invariant is asserted on the mutant path. A separate get-value run
    is parsed strictly and its selected path is independently replayed below.
    UNSAT here is bounded/seeded only; unknown never means no bug.
    """
    pairs = m.steps()
    steps = dict(pairs)
    if len(steps) != len(pairs) or any(label not in steps for label in prefix):
        raise ValueError("Invalid transition inventory or scenario prefix")
    indices = {label: i for i, (label, _) in enumerate(pairs)}
    if any(label not in steps for label in changed_labels):
        raise ValueError("Unknown changed transition")
    attempts = []
    sizes = [len(fixed_suffix)] if fixed_suffix is not None else range(1, max_suffix + 1)
    for depth in sizes:
        total = len(prefix) + depth
        declarations = "\n".join(f"(declare-const {key}_t{t} {typ})"
                                  for t in range(total + 1) for key, typ in m.types.items())
        terms = [lift(m, m.init(), 0)]
        terms.extend(lift(m, steps[label], t) for t, label in enumerate(prefix))
        for offset in range(depth):
            t = len(prefix) + offset
            if fixed_suffix is None:
                declarations += f"\n(declare-const choice_{offset} Int)"
                terms.append(o(*(a(eq(f"choice_{offset}", str(i)), lift(m, form, t))
                                 for i, (_, form) in enumerate(pairs))))
            else:
                terms.append(lift(m, steps[fixed_suffix[offset]], t))
        if changed_labels and fixed_suffix is None:
            terms.append(o(*(eq(f"choice_{offset}", str(indices[label]))
                             for offset in range(depth) for label in changed_labels)))
        terms.append(lift(m, target, total - 1 if transition_target else total))
        goal = a(*terms)
        rec = evidence.check(f"{name}/suffix_{depth}", declarations, goal, "sat")
        attempts.append(rec)
        if rec["status"] == "unknown":
            return {"status": "unknown", "reachable": False, "attempts": attempts}
        if rec["status"] == "unsat":
            continue
        aliases = {}
        if fixed_suffix is None:
            aliases.update({f"pick_{i}": ("Int", f"choice_{i}") for i in range(depth)})
        # Keep an actionable per-step view of the exercised line, including
        # payload values; other lines still participate in the full formula.
        fields = [f"l0__{field}" for field in ("latest", "mem", "owner", "tx", "kind", "phase")]
        fields += [f"l0__{field}_{c}" for c in range(m.n) for field in (
            "mode", "val", "wait", "inv", "ack", "recall", "wb", "wbv", "grS", "grM", "grv", "gack")]
        for t in range(total + 1):
            aliases.update({f"state_{t}_{key}": (m.types[key], f"{key}_t{t}") for key in fields})
            aliases[f"state_{t}_latest_payload"] = ("Int", f"(select payload_0_t{t} l0__latest_t{t})")
            aliases[f"state_{t}_memory_payload"] = ("Int", f"(select payload_0_t{t} l0__mem_t{t})")
        definitions = "\n".join(f"(define-fun {key} () {typ} {expr})" for key, (typ, expr) in aliases.items())
        script = evidence.script(declarations + "\n" + definitions, goal)
        script += "(get-value (" + " ".join(aliases) + "))\n"
        path = evidence.root / f"{name}/model.smt2"
        path.write_text(script)
        raw = eval_z3(script)
        path.with_suffix(".stdout").write_text(raw)
        values = read_values(raw, aliases)
        suffix = (list(fixed_suffix) if fixed_suffix is not None else
                  [pairs[values[f"pick_{i}"]][0] for i in range(depth)])
        full_path = list(prefix) + suffix
        # Replay the exact solver-selected transitions and scalar model. The
        # replay is a standalone SAT query with no disjunction or selectors.
        replay_terms = [lift(m, m.init(), 0)]
        replay_terms.extend(lift(m, steps[label], t) for t, label in enumerate(full_path))
        replay_terms.append(lift(m, target, total - 1 if transition_target else total))
        for key, (typ, expr) in aliases.items():
            if key.startswith("pick_"):
                continue
            value = values[key]
            literal = (str(value).lower() if typ == "Bool" else
                       str(value) if value >= 0 else f"(- {-value})")
            replay_terms.append(eq(expr, literal))
        replay = evidence.check(f"{name}/replay", declarations, a(*replay_terms), "sat")
        if replay["status"] != "sat":
            raise RuntimeError("Solver-selected counterexample did not replay")
        states = [{key.removeprefix(f"state_{t}_"): val for key, val in values.items()
                   if key.startswith(f"state_{t}_")} for t in range(total + 1)]
        result = {"status": "sat", "reachable": True, "seed_steps": len(prefix),
                  "searched_suffix_steps": depth, "steps": total, "path": full_path,
                  "states": states, "attempts": attempts, "replay": replay,
                  "model_query_sha256": sha(script), "search": "seeded; all full-model suffix transitions",
                  "claim": "reachable target in this model; no shortest/global reachability claim"}
        (evidence.root / f"{name}/trace.json").write_text(json.dumps(result, indent=2) + "\n")
        return result
    return {"status": "not_found_within_seeded_bound", "reachable": False, "attempts": attempts}
