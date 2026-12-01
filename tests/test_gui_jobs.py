"""Real subprocess tests for cancellation, failure cleanup and result reporting."""
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from gui_jobs import ProcessBatch


class ProcessBatchTests(unittest.TestCase):
    def run_batch(self, commands, callback=None, cancelled=False):
        with tempfile.TemporaryDirectory() as tmp:
            runner = ProcessBatch(tmp, kill_delay=.2)
            events = []
            def emit(event, value):
                events.append((event, value))
                if callback:
                    callback(runner, event, value)
            if cancelled:
                runner.cancel()
            result = runner.run(commands, tmp, emit)
            log = (Path(tmp) / "gui.log").read_text()
            self.assertEqual(sum(event == "finished" for event, _ in events), 1)
            self.assertIsNone(runner.process)
            return result, events, log

    def test_success_streams_output_and_records_every_exit(self):
        result, _, log = self.run_batch([[sys.executable, "-c", "print('one')"],
                                         [sys.executable, "-c", "print('two')"]])
        self.assertEqual(result["state"], "completed")
        self.assertEqual(result["returncodes"], [0, 0])
        self.assertIn("one", log)
        self.assertIn("two", log)

    def test_failure_does_not_run_later_jobs(self):
        result, _, log = self.run_batch([[sys.executable, "-c", "raise SystemExit(7)"],
                                         [sys.executable, "-c", "print('must not run')"]])
        self.assertEqual(result["state"], "failed")
        self.assertEqual(result["returncodes"], [7])
        self.assertNotIn("must not run", log)

    def test_cancel_before_start_or_between_jobs_never_starts_next_job(self):
        commands = [[sys.executable, "-c", "print('one')"],
                    [sys.executable, "-c", "print('must not run')"]]
        result, _, _ = self.run_batch(commands, cancelled=True)
        self.assertEqual(result["state"], "cancelled")
        self.assertEqual(result["returncodes"], [])
        result, _, log = self.run_batch(commands, callback=lambda runner, event, value:
                                        runner.cancel() if event == "job_done" else None)
        self.assertEqual(result["state"], "cancelled")
        self.assertEqual(result["returncodes"], [0])
        self.assertNotIn("must not run", log)

    @unittest.skipUnless(os.name == "posix", "POSIX process-group escalation")
    def test_cancel_escalates_when_process_ignores_termination(self):
        code = "import signal,time; signal.signal(signal.SIGTERM, signal.SIG_IGN); print('ready',flush=True); time.sleep(10)"
        start = time.monotonic()
        result, _, _ = self.run_batch([[sys.executable, "-c", code]], callback=lambda runner, event, value:
                                       runner.cancel() if event == "text" and value.strip() == "ready" else None)
        self.assertEqual(result["state"], "cancelled")
        self.assertLess(time.monotonic() - start, 5)
        self.assertLess(result["returncodes"][0], 0)

    @unittest.skipUnless(os.name == "posix", "POSIX process-group cleanup")
    def test_cancel_stops_descendant_holding_the_output_pipe(self):
        child = "import signal,time; signal.signal(signal.SIGTERM,signal.SIG_IGN); print('child-ready',flush=True); time.sleep(10)"
        code = f"import subprocess,sys,time; subprocess.Popen([sys.executable,'-c',{child!r}]); time.sleep(10)"
        start = time.monotonic()
        result, _, _ = self.run_batch([[sys.executable, "-c", code]], callback=lambda runner, event, value:
                                       runner.cancel() if event == "text" and value.strip() == "child-ready" else None)
        self.assertEqual(result["state"], "cancelled")
        self.assertLess(time.monotonic() - start, 5)

    def test_missing_executable_and_invalid_output_bytes_are_handled(self):
        result, _, _ = self.run_batch([["/nonexistent/cache-proof-test-executable"]])
        self.assertEqual(result["state"], "failed")
        self.assertIn("FileNotFoundError", result["error"])
        result, _, log = self.run_batch([[sys.executable, "-c", "import os; os.write(1,b'bad\\xff\\n')"]])
        self.assertEqual(result["state"], "completed")
        self.assertIn("bad\ufffd", log)

    def test_log_creation_failure_still_signals_completion(self):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "gui.log").mkdir()
            events = []
            outcome = ProcessBatch(tmp).run([[sys.executable, "-c", "print('not launched')"]], tmp,
                                             lambda event, value: events.append((event, value)))
            self.assertEqual(outcome["state"], "failed")
            self.assertIn("IsADirectoryError", outcome["error"])
            self.assertEqual(sum(event == "finished" for event, _ in events), 1)


if __name__ == "__main__":
    unittest.main()
