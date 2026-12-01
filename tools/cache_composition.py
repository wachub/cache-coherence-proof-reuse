"""Local assume/guarantee safety rules for the asynchronous cache models.

This checks a one-step logical rule and concrete cache premises. It does not
mechanize the temporal/realizability theorem of Abadi and Lamport.
"""
from itertools import combinations
import json

from handoff_contracts import a, neg, eq, imp, handoff_clauses
from handoff_evidence import sha, substitute

RULE_DECLARATIONS = "\n".join(f"(declare-const {key} Bool)" for key in ("I", "B", "K", "A", "P"))
RULE_PREMISES = {
    "projection": imp("I", "K"),
    "bridge": imp(a("I", "B"), "A"),
    "client": imp(a("K", "A"), "P"),
}


def rule_goal(omit=None):
    if omit is not None and omit not in RULE_PREMISES:
        raise ValueError(omit)
    return a(*(value for key, value in RULE_PREMISES.items() if key != omit),
             "I", "B", neg("P"))


def contract_projection_goals(client, model):
    guarantee = a(*handoff_clauses(model).values())
    return {f"line{line}_contracts_supply_client_invariant":
            a(guarantee, neg(client.project(model, line, 0, client.invariant(True))))
            for line in range(model.k)}


def ack_progress_goals(model):
    """Construct a legal successor and prove wait-count descent for every pair.

    Enabledness uses the real transition with an explicit next-state assignment,
    rather than assuming that a transition's guard is sufficient.
    """
    if model.edit != "batch_ack":
        return {}
    steps = dict(model.steps())
    goals = {}
    for line in range(model.k):
        wait = lambda nxt: "(+ " + " ".join(
            f"(ite {model.pl(line, 'wait', c, nxt=nxt)} 1 0)" for c in range(model.n)) + ")"
        for c, d in combinations(range(model.n), 2):
            label = f"l{line}::dir:accept_ack_pair_c{c}_c{d}"
            step = steps[label]
            ready = a(*(model.pl(line, field, core)
                        for core in (c, d) for field in ("ack", "wait")))
            changed = {f"l{line}__{field}_{core}" for core in (c, d)
                       for field in ("ack", "wait", "share")}
            successor = {model.v(key, True): "false" if key in changed else model.v(key)
                         for key in model.keys}
            name = f"line{line}_pair{c}_{d}"
            goals[name + "_enabled_when_ready"] = a(ready, neg(substitute(step, successor)))
            goals[name + "_removes_two_waits"] = a(step, neg(eq(wait(True), f"(- {wait(False)} 2)")))
    return goals


def validate_record(evidence, record, declarations, goal):
    script = evidence.script(declarations, goal)
    try:
        query = evidence.root / record["query"]
        if not query.resolve().is_relative_to(evidence.root.resolve()):
            raise ValueError("Composition evidence must belong to this run")
        content = query.read_text()
    except (KeyError, OSError, UnicodeError, TypeError) as exc:
        raise ValueError("Composition query artifact is missing or invalid") from exc
    if (record.get("status") != "unsat" or record.get("passed") is not True
            or record.get("expected") != "unsat"
            or record.get("query_sha256") != sha(script)
            or record.get("solver_version") != evidence.version
            or record.get("timeout_ms") != evidence.timeout_ms
            or record.get("seed") != evidence.seed
            or content != script):
        raise ValueError("Composition dependency is absent, failed, changed, or unproved")


def backend_safety_goals(m):
    from handoff_contracts import o
    return {"initial": a(m.init(), neg(m.inv())),
            "induction": a(m.inv(), m.T(), neg(m.inv(True))),
            "badflag": a(m.inv(), m.v("bad")),
            "speculative_interface": a(m.inv(), o(*(f for _, f in m.delta_steps())), neg(m.interface_contract())),
            **{f"line{line}_safety": a(m.inv(), m.map_line(m.p.bad(), line)) for line in range(m.k)}}


def compose_applications(evidence, client, model, prefix, rule, client_proofs, gates):
    """Apply the checked rule by substitution; never label an application UNSAT.

    Existing backend induction and all gates remain mandatory. Each derived
    conclusion cites exact theorem, projection and bridge queries. No on-disk
    proof result from an earlier invocation is imported.
    """
    if not gates or not all(g.get("status") == "unsat" and g.get("passed") is True for g in gates):
        raise ValueError("Fresh backend gates are required before composition")
    if client.n != model.n:
        raise ValueError("Client and backend core counts differ")
    validate_record(evidence, rule, RULE_DECLARATIONS, rule_goal())
    bridges = client.bridge_goals(model)
    by_name = {g["name"].rsplit("/", 1)[-1]: g for g in gates}
    if len(by_name) != len(gates):
        raise ValueError("Duplicate composition gate names")
    from line_composition import SymbolicLineClient
    from handoff_evidence import macro_goals
    required = backend_safety_goals(model) | bridges | contract_projection_goals(client, model)
    required.update({name: a(model.inv(), model.T(), neg(clause))
                     for name, clause in handoff_clauses(model).items()})
    if model.edit == "batch_ack":
        from handoff_contracts import HandoffSpec
        required.update(macro_goals(HandoffSpec(model.n, model.k, model.variant), model))
        required.update(ack_progress_goals(model))
    symbolic = SymbolicLineClient(model.n)
    model_declarations = model.declarations()
    symbolic_declarations = symbolic.declarations()
    contexts = {name: (model_declarations, goal) for name, goal in required.items()}
    contexts.update({name: (symbolic_declarations, goal) for name, goal in symbolic.goals().items()})
    contexts["local_safety"] = (RULE_DECLARATIONS, rule_goal())
    if set(by_name) != set(contexts):
        raise ValueError("Composition gate inventory is missing or unexpected")
    for name, (declarations, goal) in contexts.items():
        validate_record(evidence, by_name[name], declarations, goal)
    projection = by_name["client_contract_projection"]
    validate_record(evidence, projection, model.declarations(), bridges["client_contract_projection"])
    proofs = {p["name"].rsplit("/", 1)[-1]: p for p in client_proofs}
    if len(proofs) != len(client_proofs) or set(proofs) != set(client.goals()):
        raise ValueError("Client proof inventory is missing or duplicated")
    pairs = model.steps()
    steps = dict(pairs)
    if len(steps) != len(pairs):
        raise ValueError("Duplicate backend transition labels")
    client_goals = client.goals()
    declarations = model.declarations()
    invariant = model.inv()
    applications = []
    for c in range(model.n):
        for op in ("read", "store", "cas"):
            name = f"{op}_core{c}"
            lemma = proofs[name]
            validate_record(evidence, lemma, client.declarations(), client_goals[name])
            bridge_name = f"client_step_bridge_{op}_core{c}"
            bridge = by_name[bridge_name]
            validate_record(evidence, bridge, declarations, bridges[bridge_name])
            for line in range(model.k):
                binding = {
                    "I": invariant, "B": steps[f"core{c}:complete_{op}_line{line}"],
                    "K": client.project(model, line, c, client.invariant()),
                    "A": client.project(model, line, c, client.operation(c, op)),
                    "P": client.project(model, line, c, client.postcondition(c, op)),
                }
                path = evidence.root / prefix / "composition" / f"line{line}_{name}.json"
                path.parent.mkdir(parents=True, exist_ok=True)
                artifact = {"substitution": binding, "conclusion_violation": a(binding["I"], binding["B"], neg(binding["P"])),
                            "dependencies": [{key: dep[key] for key in ("name", "query", "query_sha256")}
                                             for dep in (rule, projection, bridge, lemma)],
                            "applicability_gates": [{key: gate[key] for key in ("name", "query", "query_sha256")}
                                                    for gate in gates]}
                path.write_text(json.dumps(artifact, indent=2) + "\n")
                applications.append({"name": f"line{line}_{name}", "status": "derived",
                                     "source": "local_composition_rule", "solver_calls": 0,
                                     "artifact": str(path.relative_to(evidence.root)),
                                     "sha256": sha(path.read_text())})
    return applications
