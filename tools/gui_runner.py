"""Command construction and result discovery for the verification GUI."""
from __future__ import annotations

import json
import ctypes
import re
from pathlib import Path
import shlex
import sys
from proof_run import atomic_json

ROOT = Path(__file__).resolve().parents[1]
PRESETS = {
    "Compose client proofs": {"kind": "compose", "cores": 4, "lines": [2, 3], "variant": "both", "timeout_ms": 30000},
    "MOESI composition smoke": {"kind": "compose", "cores": 3, "lines": [1], "variant": "MOESI", "timeout_ms": 15000},
    "Any-line client proof": {"kind": "line-rule", "cores": 4, "lines": [2], "variant": "both", "timeout_ms": 30000},
    "Smoke test": {"kind": "safety", "cores": 2, "lines": [1], "variant": "both", "timeout_ms": 10000},
    "Safety release matrix": {"kind": "safety", "cores": 4, "lines": [2, 3], "variant": "both", "timeout_ms": 20000},
    "Progress matrix": {"kind": "progress", "cores": 4, "lines": [2, 3], "variant": "both", "timeout_ms": 30000},
    "Starvation freedom": {"kind": "starvation", "cores": 4, "lines": [2, 3], "variant": "both", "timeout_ms": 30000},
}
TOOLS = {
    "safety": "verify_mesi_moesi_v20.py",
    "progress": "verify_extended_progress_v20.py",
    "starvation": "starvation_verify.py",
    "focused": "verify_extended_focused_v20.py",
    "handoff": "verify_handoff.py",
    "compose": "verify_handoff.py",
    "line-rule": "line_composition.py",
    "witnesses": "../experiments/12_mesi_moesi/witnesses.py",
    "mutants": "../experiments/12_mesi_moesi/negative_controls.py",
    "unit-tests": None,
}


def parse_line_counts(value: str) -> list[int]:
    value = value.strip()
    if not re.fullmatch(r"[0-9]+(?:(?:\s*,\s*|\s+)[0-9]+)*", value):
        raise ValueError("Enter positive line counts, such as 4 or 2, 4, 8")
    counts = list(dict.fromkeys(int(n) for n in re.split(r"[\s,]+", value)))
    if any(n < 1 for n in counts):
        raise ValueError("Line counts must be positive integers")
    return counts


def solver_environment() -> str:
    try:
        lib = ctypes.CDLL("libz3.so.4")
        lib.Z3_get_full_version.restype = ctypes.c_char_p
        version = lib.Z3_get_full_version().decode("utf-8", errors="replace")
        return f"Python {sys.version.split()[0]} · Z3 {version}"
    except (OSError, AttributeError) as exc:
        return f"Python {sys.version.split()[0]} · Z3 unavailable ({exc})"


def build_commands(kind: str, cores: int, lines: list[int], variant: str,
                   timeout_ms: int, output_root: Path, check_mutants: bool = False,
                   candidate: str = "batch_ack"
                   ) -> list[list[str]]:
    if kind not in TOOLS:
        raise ValueError(f"Unknown verification type: {kind}")
    if kind == "unit-tests":
        return [[sys.executable, "-m", "unittest", "discover", "-s", "tests", "-q"]]
    if kind == "line-rule":
        if cores < 1 or timeout_ms <= 0:
            raise ValueError("The line-rule proof requires positive cores and timeout")
        return [[sys.executable, str(ROOT / "tools/line_composition.py"), "--cores", str(cores),
                 "--timeout-ms", str(timeout_ms), "--output-dir", str(Path(output_root).resolve() / "symbolic_lines")]]
    if cores < 1 or not lines or any(line < 1 for line in lines):
        raise ValueError("Choose at least one core and one valid line count")
    if variant not in ("MESI", "MOESI", "both"):
        raise ValueError(f"Unknown protocol variant: {variant}")
    if timeout_ms < 0:
        raise ValueError("Timeout must be zero or greater")

    output_root = Path(output_root).resolve()
    commands = []
    if kind == "mutants":
        return [[sys.executable, str(ROOT / "experiments/12_mesi_moesi/negative_controls.py"),
                 str(output_root / "mutants")]]
    if kind == "witnesses":
        for line_count in lines:
            out = output_root / f"witnesses/{cores}cores_{line_count}lines"
            commands.append([sys.executable, str(ROOT / "experiments/12_mesi_moesi/witnesses.py"),
                "--cores", str(cores), "--lines", str(line_count), "--out", str(out)])
        return commands
    if kind in ("handoff", "compose", "starvation"):
        if kind != "starvation" and cores < 3:
            raise ValueError("Handoff composition requires at least 3 cores")
        if timeout_ms <= 0:
            raise ValueError("Handoff composition requires a positive query timeout")
        if candidate not in ("baseline", "batch_ack"):
            raise ValueError("Unknown candidate backend")
        out = output_root / ("starvation" if kind == "starvation" else "handoff")
        cmd = [sys.executable, str(ROOT / "tools" / TOOLS[kind]),
               "--cores", str(cores), "--lines", *map(str, lines),
               "--variant", variant, "--timeout-ms", str(timeout_ms),
               "--output-dir", str(out)]
        cmd.extend(["--candidate", candidate])
        if kind != "starvation":
            cmd.append("--no-cache")
        if check_mutants and kind != "starvation":
            cmd.append("--check-mutants")
        return [cmd]

    variants = ("MESI", "MOESI") if variant == "both" and kind != "focused" else (variant,)
    for line_count in lines:
        for selected_variant in variants:
            label = f"{kind}/{selected_variant.lower()}_{cores}cores_{line_count}lines"
            out = output_root / label
            cmd = [sys.executable, str(ROOT / "tools" / TOOLS[kind]),
                   "--cores", str(cores), "--lines", str(line_count),
                   "--timeout-ms", str(timeout_ms), "--out", str(out)]
            if kind != "focused":
                cmd.extend(["--variant", selected_variant])
            commands.append(cmd)
    return commands


def read_summaries(output_root: Path) -> list[dict]:
    """Load generated JSON summaries without treating missing/partial files as proof."""
    summaries = []
    paths = {path for pattern in ("summary.json", "witness_summary.json", "negative_controls_summary.json")
             for path in Path(output_root).rglob(pattern)}
    for path in sorted(paths):
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
            if not isinstance(data, dict):
                raise ValueError("Summary must be a JSON object")
            if path.name != "summary.json":
                if not data or not all(isinstance(v, dict) and type(v.get("passed")) is bool for v in data.values()):
                    raise ValueError("Invalid witness/control summary")
                data = {"passed": all(v["passed"] for v in data.values()), "checks": list(data.values())}
        except (OSError, UnicodeError, ValueError) as exc:
            data = {"passed": None, "error": str(exc)}
        summaries.append({"path": path, "data": data})
    return summaries


def assess_run(kind, job_count, outcome, summaries):
    if outcome["state"] != "completed":
        return outcome["state"]
    if kind == "unit-tests":
        return "completed"
    expected = job_count * (2 if kind == "focused" else 1)
    statuses = [summarize_result(item)[0] for item in summaries]
    if "FAILED" in statuses:
        return "failed"
    if len(summaries) != expected or any(status != "PASS" for status in statuses):
        return "incomplete"
    return "completed"


def read_log_tail(path, limit=2 * 1024 * 1024):
    with Path(path).open("rb") as stream:
        size = stream.seek(0, 2)
        stream.seek(max(0, size - limit))
        text = stream.read().decode("utf-8", errors="replace")
    return ("[Earlier output omitted; full output is in gui.log]\n" if size > limit else "") + text


def update_run_record(run_dir: Path, updates: dict) -> dict:
    run_dir = Path(run_dir)
    run_dir.mkdir(parents=True, exist_ok=True)
    path = run_dir / "run.json"
    try:
        record = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(record, dict):
            record = {}
    except (OSError, UnicodeError, ValueError):
        record = {}
    record.update(updates)
    atomic_json(path, record)
    return record


def run_history(output_root: Path) -> list[Path]:
    root = Path(output_root)
    if not root.exists():
        return []
    runs = []
    for path in root.glob("run_*"):
        try:
            if path.is_dir() and (path / "run.json").is_file():
                runs.append((path.stat().st_mtime, path))
        except OSError:
            continue
    return [path for _, path in sorted(runs, key=lambda item: item[0], reverse=True)]


def render_run_report(run_dir: Path) -> str:
    run_dir = Path(run_dir)
    record = json.loads((run_dir / "run.json").read_text(encoding="utf-8"))
    lines = ["# Verification run report", "", f"- Status: **{record.get('state', 'unknown')}**",
             f"- Started: {record.get('started_at', 'unknown')}",
             f"- Finished: {record.get('completed_at', 'in progress')}",
             f"- Check: {record.get('kind', 'unknown')}",
             f"- Configuration: {record.get('cores', '—')} cores; lines {record.get('lines', '—')}; {record.get('variant', '—')}",
             f"- Candidate: {record.get('candidate', 'not recorded')}",
             f"- Timeout: {record.get('timeout_ms', '—')} ms", "",
             "## Results", ""]
    summaries = read_summaries(run_dir)
    if summaries:
        for item in summaries:
            status, count, _ = summarize_result(item)
            count_text = f" ({count} result entries)" if count is not None else ""
            lines.append(f"- **{status}** — `{item['path'].relative_to(run_dir)}`{count_text}")
            if "client_lemmas_reused" in item["data"] or "symbolic_lines" in item["data"]:
                lines.extend(composition_findings(item["data"]))
            if "temporal_theorem" in item["data"]:
                lines.extend(starvation_findings(item["data"]))
    else:
        lines.append("No complete verifier summary was generated.")
    lines += ["", "## Commands", ""]
    for command in record.get("commands", []):
        lines += ["```sh", shlex.join(command), "```", ""]
    lines += ["## Saved output", "", f"- Live log: `{run_dir / 'gui.log'}`", "",
              "Concrete backend scope is limited to the selected configurations. General rule/theorem scope and assumptions are reported separately above."]
    return "\n".join(lines) + "\n"


def composition_findings(data: dict) -> list[str]:
    """Show checked obligations separately from temporal properties and suite controls."""
    rows = []
    if "symbolic_lines" in data:
        proof = data["symbolic_lines"]
        rows.append("Arbitrary-line abstract client composition: " + ("PASS" if proof.get("passed") is True else "UNPROVED") +
                    f" ({proof['cores']} fixed cores; any finite positive line count).")
        rows.append("Concrete MESI/MOESI backend results below cover only their selected line counts.")
    if "composition_rule" in data:
        rule = data["composition_rule"]
        rows.append("Local safety composition rule: " + ("UNSAT (checked)" if rule.get("passed") is True and rule.get("status") == "unsat" else "UNPROVED"))
    for model in data.get("models", []):
        label = f"{model['variant']} / {model['cores']} cores / {model['lines']} lines / {model['edit']}"
        if model["edit"] not in ("baseline", "batch_ack"):
            rows.append(f"{label}: negative control {'detected' if model.get('passed') is True else 'failed or incomplete'}")
            continue
        gates_ok = model.get("fresh_gates_passed") is True
        status = "PASS" if gates_ok else "FAILED / UNPROVED"
        applied = gates_ok and model.get("passed") is True
        rows.append(f"{label}: safety and interface gates {status}; "
                    f"Read + Store + CAS {'applied' if applied else 'not established'}; "
                    f"{model.get('client_lemmas_reused', 0)} client lemmas reused")
        if "composition_applications" in model:
            rows.append(f"  {len(model['composition_applications'])} local conclusions derived from the rule; artifact dependencies recorded.")
        progress = model.get("local_progress", [])
        if progress:
            proved = all(p.get("passed") is True and p.get("status") == "unsat" for p in progress)
            rows.append("  Pair-ack enabledness and removal of two wait obligations: " + ("PASS (local only)" if proved else "UNPROVED"))
    rows += ["Global deadlock / progress: not checked for the candidate in this composition run.",
             "Global temporal liveness and full SC trace refinement: unproved."]
    return rows


def starvation_findings(data: dict) -> list[str]:
    temporal = data.get("temporal_theorem", {})
    rows = ["General conditional starvation theorem: " + ("Lean checked" if temporal.get("passed") is True else "UNPROVED"),
            temporal.get("prover", "Lean result unavailable")]
    for model in data.get("models", []):
        checked = model.get("checks", [])
        proved = (model.get("passed") is True and bool(checked) and
                  all(c.get("passed") is True and c.get("status") == "unsat" for c in checked))
        rows.append(f"{model['variant']} / {model['cores']} cores / {model['lines']} lines / {model['edit']}: "
                    f"concrete premises {'PASS' if proved else 'UNPROVED'} ({len(checked)} obligations)")
    rows += ["Property: every issued architectural request eventually completes, under the stated fairness assumptions.",
             "Fairness: " + "; ".join(data.get("fairness", [])),
             "General theorem covers infinite traces. Concrete SMT encoding and solver validity are trusted; SMT proofs are not replayed in Lean.",
             "No all-size concrete backend theorem, unconditional scheduling guarantee, or full SC refinement.",
             "Unconfirmed speculative work is outside this completion guarantee."]
    return rows


def starvation_details(data: dict) -> str:
    lines = ["CONDITIONAL STARVATION FREEDOM", "", *starvation_findings(data), "",
             "QUEUED-REQUEST RANK", "stride = 9 + 4 * cores",
             "queued: stride * (round-robin distance + 1) + service rank",
             "already servicing: service rank", "",
             "Pending rank is nonnegative, never increases, and strictly decreases on each",
             "line servicing/start step while the request remains pending.",
             "Weak fairness of the combined line event forces grant delivery.",
             "Weak ask fairness and strong completion fairness force the same issued request to complete.",
             "The invariant ties each active grant to its CPU operation; protocol transitions are unchanged.", "",
             "KERNEL-CHECKED SOURCES"]
    for source in data.get("temporal_theorem", {}).get("sources", []):
        lines += [source["file"], "SHA-256: " + source["sha256"], "Axioms: " + ", ".join(source["axioms"])]
    lines += ["", "NEGATIVE CONTROLS"]
    for model in data.get("models", []):
        for control in model.get("negative_controls", []):
            lines.append(f"{control['status']} (expected {control['expected']}): {control['query']}")
    lines += ["", "See docs/STARVATION_FREEDOM.md for the full statement, mappings and reproduction commands."]
    return "\n".join(lines)


def composition_rule_details(data=None):
    lines = ["LOCAL CACHE SAFETY COMPOSITION", "",
             "I: concrete backend invariant     B: concrete completion step",
             "K: client permission/value invariant     A: abstract operation",
             "P: the operation's correct result and preserved client invariant", "",
             "Premise 1: I implies K (projection).",
             "Premise 2: I and B imply A (actual-step bridge).",
             "Premise 3: K and A imply P (checked client lemma).",
             "Conclusion: I and B imply P.", "",
             "The rule is checked over unconstrained Boolean predicates. Dropping each premise",
             "in turn must yield a SAT counterexample. This is a local logical rule inspired by",
             "assume/guarantee reasoning, not a formalization of Abadi–Lamport's temporal theorem.", "",
             "CACHE PREMISES", "Handoff guarantees imply the next client permission/value invariant.",
             "Every concrete Read, Store and CAS completion is checked against its abstract step.",
             "Backend initialization and full induction remain fresh proof gates.", "",
             "LOCAL PROGRESS", "For each pair: two ready acknowledgements have an explicit legal successor,",
             "and consuming the pair removes exactly two wait obligations.",
             "This does not prove global deadlock freedom, starvation freedom or eventual completion."]
    lines += ["", "ARBITRARY LINE COMPOSITION", "Abstract client state is an array indexed by symbolic line numbers.",
              "Read/Store/CAS steps preserve an arbitrary observer line, including when it differs",
              "from the active line. The proof does not enumerate a maximum number of lines.",
              "Contract-conforming environment steps supply permissions and preserve the client invariant.",
              "The fixed core count is retained. Concrete MESI/MOESI backend checks still run at",
              "the line counts you select; an all-line concrete backend theorem remains open."]
    if data is not None and ("composition_rule" in data or "symbolic_lines" in data):
        lines += ["", "RUN EVIDENCE"]
        if "composition_rule" in data:
            lines.append("Rule query: " + data["composition_rule"]["query"])
        for record in data.get("rule_negative_controls", []):
            lines.append(f"{record['name']}: {record['status']} (expected {record['expected']})")
        lines.extend(composition_findings(data))
        symbolic = data.get("symbolic_lines", {})
        for record in symbolic.get("checks", []) + symbolic.get("witnesses", []) + ([symbolic["negative_control"]] if "negative_control" in symbolic else []):
            lines.append(f"{record['status']}: {record['query']}")
        for model in data.get("models", []):
            for record in model.get("contract_supply", []) + model.get("local_progress", []):
                lines.append(f"{record['status']}: {record['query']}")
            for application in model.get("composition_applications", []):
                lines.append(f"DERIVED: {application['artifact']}")
    elif data is not None:
        lines += ["", "No local composition-rule evidence is present in this saved run."]
    return "\n".join(lines)


def summarize_result(summary: dict) -> tuple[str, int | None, int | None]:
    data = summary["data"]
    passed = data.get("passed", data.get("pass"))
    count = data.get("count", data.get("checks"))
    if isinstance(count, list):
        count = len(count)
    if count is None and isinstance(data.get("results"), list):
        count = len(data["results"])
    if count is None and isinstance(data.get("models"), list):
        count = len(data["models"])
    if count is None and isinstance(data.get("symbolic_lines"), dict):
        checks = data["symbolic_lines"].get("checks")
        if isinstance(checks, list):
            count = len(checks)
    if isinstance(count, bool) or not isinstance(count, int):
        count = None
    status = "INCOMPLETE"
    if passed is False:
        status = "FAILED"
    elif passed is True and count is not None and count > 0 and data.get("state") in (None, "completed"):
        status = "PASS"
    return status, count, data.get("cores")
