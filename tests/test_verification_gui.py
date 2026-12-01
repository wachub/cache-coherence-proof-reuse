from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from gui_runner import (PRESETS, build_commands, composition_findings, composition_rule_details, parse_line_counts, read_summaries, render_run_report,
                        assess_run, read_log_tail, run_history, summarize_result, update_run_record, starvation_findings, starvation_details)


class VerificationGuiRunnerTests(unittest.TestCase):
    def test_starvation_uses_real_backend_and_kernel_entry_point(self):
        with tempfile.TemporaryDirectory() as tmp:
            command = build_commands("starvation", 2, [2, 3], "MOESI", 15000, Path(tmp), True, "baseline")[0]
            self.assertIn("starvation_verify.py", command[1])
            self.assertEqual(command[command.index("--candidate")+1], "baseline")
            self.assertEqual(command[command.index("--lines")+1:command.index("--variant")], ["2", "3"])
            self.assertNotIn("--no-cache", command)
            self.assertNotIn("--check-mutants", command)
            self.assertEqual(PRESETS["Starvation freedom"]["kind"], "starvation")
            with self.assertRaises(ValueError):
                build_commands("starvation", 4, [2], "MESI", 0, Path(tmp))

    def test_starvation_results_separate_kernel_premises_and_assumptions(self):
        data = {"temporal_theorem": {"passed": True, "prover": "Lean"},
                "models": [{"variant": "MOESI", "cores": 4, "lines": 2, "edit": "batch_ack", "passed": True,
                            "checks": [{"passed": True, "status": "unknown"}]}],
                "fairness": ["SF per-core completion event"]}
        findings = "\n".join(starvation_findings(data))
        self.assertIn("Lean checked", findings)
        self.assertIn("concrete premises UNPROVED", findings)
        self.assertIn("SF per-core completion event", findings)
        self.assertIn("not replayed in Lean", findings)
        data["models"][0]["checks"][0]["status"] = "unsat"
        self.assertIn("concrete premises PASS", "\n".join(starvation_findings(data)))
        data["temporal_theorem"]["passed"] = False
        self.assertIn("theorem: UNPROVED", starvation_details(data))

    def test_line_counts_accept_arbitrary_positive_counts_and_lists(self):
        self.assertEqual(parse_line_counts("1024"), [1024])
        self.assertEqual(parse_line_counts("2, 4, 8 16, 4"), [2, 4, 8, 16])
        with tempfile.TemporaryDirectory() as tmp:
            command = build_commands("compose", 4, parse_line_counts("4, 8"), "MOESI", 15000, Path(tmp))[0]
            self.assertEqual(command[command.index("--lines")+1:command.index("--variant")], ["4", "8"])

    def test_line_counts_reject_empty_zero_negative_and_noninteger_input(self):
        for value in ("", "0", "-2", "2.5", "2,,3", "1,", "four", "2-4"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                parse_line_counts(value)

    def test_general_line_mode_does_not_instantiate_a_concrete_line_count(self):
        with tempfile.TemporaryDirectory() as tmp:
            command = build_commands("line-rule", 4, [], "MOESI", 15000, Path(tmp))[0]
            self.assertIn("line_composition.py", command[1])
            self.assertNotIn("--lines", command)
            self.assertNotIn("--variant", command)
            self.assertNotIn("--candidate", command)
            with self.assertRaises(ValueError):
                build_commands("line-rule", 4, [], "both", 0, Path(tmp))

    def test_safety_builds_separate_commands_per_variant_and_line_count(self):
        with tempfile.TemporaryDirectory() as tmp:
            commands = build_commands("safety", 4, [2, 3], "both", 15000, Path(tmp))
        self.assertEqual(len(commands), 4)
        rendered = [" ".join(command) for command in commands]
        self.assertTrue(any("--variant MESI" in command and "--lines 2" in command for command in rendered))
        self.assertTrue(any("--variant MOESI" in command and "--lines 3" in command for command in rendered))
        self.assertTrue(all(command[0] == sys.executable for command in commands))

    def test_focused_tool_has_no_unsupported_variant_argument(self):
        with tempfile.TemporaryDirectory() as tmp:
            commands = build_commands("focused", 4, [3], "both", 20000, Path(tmp))
        self.assertEqual(len(commands), 1)
        self.assertIn("--lines", commands[0])
        self.assertNotIn("--variant", commands[0])

    def test_progress_for_single_variant_targets_existing_entry_point(self):
        with tempfile.TemporaryDirectory() as tmp:
            commands = build_commands("progress", 2, [1], "MOESI", 8000, Path(tmp))
        self.assertEqual(len(commands), 1)
        self.assertIn("verify_extended_progress_v20.py", commands[0][1])
        self.assertEqual(commands[0][commands[0].index("--variant") + 1], "MOESI")

    def test_handoff_runs_all_selected_lines_once_and_can_enable_mutants(self):
        with tempfile.TemporaryDirectory() as tmp:
            commands = build_commands("handoff", 4, [2, 3], "both", 10000, Path(tmp), True)
        self.assertEqual(len(commands), 1)
        command = commands[0]
        self.assertEqual(command[command.index("--lines") + 1:command.index("--variant")], ["2", "3"])
        self.assertIn("--check-mutants", command)
        self.assertIn("--no-cache", command)

    def test_composer_selects_component_and_keeps_all_operations(self):
        with tempfile.TemporaryDirectory() as tmp:
            for candidate in ("baseline", "batch_ack"):
                command = build_commands("compose", 4, [2], "MESI", 15000, Path(tmp),
                                         False, candidate)[0]
                self.assertEqual(command[command.index("--candidate") + 1], candidate)
                self.assertNotIn("--client-ops", command)

    def test_moesi_composition_preset_and_command_select_moesi_backend(self):
        preset = PRESETS["MOESI composition smoke"]
        self.assertEqual((preset["kind"], preset["variant"], preset["cores"], preset["lines"]),
                         ("compose", "MOESI", 3, [1]))
        with tempfile.TemporaryDirectory() as tmp:
            command = build_commands("compose", 3, [1], "MOESI", 15000,
                                     Path(tmp))[0]
        self.assertEqual(command[command.index("--variant") + 1], "MOESI")
        self.assertEqual(command[command.index("--candidate") + 1], "batch_ack")

    def test_composer_rejects_unsupported_configuration_and_component(self):
        with tempfile.TemporaryDirectory() as tmp:
            for cores, candidate in ((2, "batch_ack"), (4, "unknown")):
                with self.assertRaises(ValueError):
                    build_commands("compose", cores, [1], "MOESI", 15000, Path(tmp), False, candidate)

    def test_composition_results_never_promote_safety_to_progress(self):
        data = {"models": [{"variant": "MOESI", "cores": 3, "lines": 1,
                            "edit": "batch_ack", "passed": True,
                            "fresh_gates_passed": True, "client_lemmas_reused": 9}]}
        findings = "\n".join(composition_findings(data))
        self.assertIn("Read + Store + CAS applied", findings)
        self.assertIn("9 client lemmas reused", findings)
        self.assertIn("not checked for the candidate", findings)
        data["models"][0]["fresh_gates_passed"] = False
        self.assertIn("not established", "\n".join(composition_findings(data)))

    def test_rule_evidence_view_does_not_treat_unknown_or_old_runs_as_proofs(self):
        self.assertIn("No local composition-rule evidence", composition_rule_details({}))
        data = {"composition_rule": {"passed": True, "status": "unknown", "query": "rule.smt2"},
                "models": []}
        self.assertIn("UNPROVED", "\n".join(composition_findings(data)))
        self.assertNotIn("UNSAT (checked)", "\n".join(composition_findings(data)))

    def test_witness_and_negative_control_actions_are_available(self):
        with tempfile.TemporaryDirectory() as tmp:
            witnesses = build_commands("witnesses", 4, [2, 3], "both", 10000, Path(tmp))
            mutants = build_commands("mutants", 4, [2], "MESI", 10000, Path(tmp))
        self.assertEqual(len(witnesses), 2)
        self.assertTrue(all("witnesses.py" in command[1] for command in witnesses))
        self.assertEqual(len(mutants), 1)
        self.assertIn("negative_controls.py", mutants[0][1])

    def test_unit_test_action_runs_the_repository_suite_without_model_settings(self):
        command = build_commands("unit-tests", 4, [], "both", 20000, Path("."))[0]
        self.assertEqual(command[1:], ["-m", "unittest", "discover", "-s", "tests", "-q"])

    def test_run_record_updates_state_without_losing_run_configuration(self):
        with tempfile.TemporaryDirectory() as tmp:
            run_dir = Path(tmp)
            first = update_run_record(run_dir, {"state": "running", "cores": 4, "lines": [2, 3]})
            last = update_run_record(run_dir, {"state": "completed", "passed": True})
            self.assertEqual(first["state"], "running")
            self.assertEqual(last, {"state": "completed", "cores": 4, "lines": [2, 3], "passed": True})

    def test_expected_presets_cover_smoke_and_two_configuration_release_runs(self):
        self.assertEqual(PRESETS["Smoke test"]["lines"], [1])
        self.assertEqual(PRESETS["Safety release matrix"]["lines"], [2, 3])
        self.assertEqual(PRESETS["Progress matrix"]["kind"], "progress")

    def test_history_finds_saved_runs_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            update_run_record(root / "run_old", {"state": "completed"})
            update_run_record(root / "run_new", {"state": "running"})
            (root / "run_partial").mkdir()
            self.assertEqual({p.name for p in run_history(root)}, {"run_old", "run_new"})

    def test_markdown_report_contains_settings_command_and_proof_result(self):
        with tempfile.TemporaryDirectory() as tmp:
            run_dir = Path(tmp) / "run_smoke"
            update_run_record(run_dir, {"state": "completed", "kind": "safety", "cores": 2,
                "lines": [1], "variant": "MESI", "timeout_ms": 10000,
                "commands": [["python3", "verify.py"]]})
            summary = run_dir / "proof" / "summary.json"
            summary.parent.mkdir()
            summary.write_text(json.dumps({"passed": True, "count": 3}), encoding="utf-8")
            report = render_run_report(run_dir)
            self.assertIn("**completed**", report)
            self.assertIn("2 cores; lines [1]; MESI", report)
            self.assertIn("**PASS**", report)
            self.assertIn("python3 verify.py", report)

    def test_rejects_invalid_settings(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(ValueError):
                build_commands("unknown", 4, [2], "MESI", 0, Path(tmp))
            with self.assertRaises(ValueError):
                build_commands("safety", 4, [], "MESI", 0, Path(tmp))
            with self.assertRaises(ValueError):
                build_commands("safety", 4, [2], "MESI", -1, Path(tmp))

    def test_summary_discovery_ignores_partial_json_and_reports_status(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            good = root / "one" / "summary.json"
            good.parent.mkdir()
            good.write_text(json.dumps({"passed": True, "checks": 7}), encoding="utf-8")
            bad = root / "two" / "summary.json"
            bad.parent.mkdir()
            bad.write_text("{", encoding="utf-8")
            summaries = read_summaries(root)
            self.assertEqual(len(summaries), 2)
            self.assertEqual(summarize_result(summaries[0])[:2], ("PASS", 7))
            self.assertEqual(summarize_result(summaries[1])[0], "INCOMPLETE")

    def test_exit_zero_does_not_promote_missing_or_partial_proofs(self):
        done = {"state": "completed"}
        good = {"data": {"passed": True, "checks": 1}}
        self.assertEqual(assess_run("compose", 1, done, []), "incomplete")
        self.assertEqual(assess_run("focused", 1, done, [good]), "incomplete")
        self.assertEqual(assess_run("focused", 1, done, [good, good]), "completed")
        self.assertEqual(assess_run("compose", 1, done, [{"data": {"passed": False}}]), "failed")
        self.assertEqual(assess_run("unit-tests", 1, done, []), "completed")
        self.assertEqual(assess_run("compose", 1, {"state": "cancelled"}, [good]), "cancelled")
        for data in ({"passed": True}, {"passed": True, "checks": []},
                     {"passed": True, "models": []}, {"passed": True, "checks": 1, "state": "running"}):
            self.assertEqual(assess_run("compose", 1, done, [{"data": data}]), "incomplete")

    def test_legacy_witness_summaries_and_malformed_json_roots(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "witness_summary.json").write_text(json.dumps({"example": {"passed": True, "result": "sat"}}))
            self.assertEqual(summarize_result(read_summaries(root)[0])[0], "PASS")
            (root / "witness_summary.json").unlink()
            for raw in ("[]", "null", '"not an object"'):
                (root / "summary.json").write_text(raw)
                self.assertEqual(summarize_result(read_summaries(root)[0])[0], "INCOMPLETE")

    def test_large_saved_logs_are_loaded_as_a_tail(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "gui.log"
            path.write_bytes(b"old output" * 200 + b"\nfinal result\n")
            tail = read_log_tail(path, limit=64)
            self.assertIn("Earlier output omitted", tail)
            self.assertTrue(tail.endswith("final result\n"))


if __name__ == "__main__":
    unittest.main()
