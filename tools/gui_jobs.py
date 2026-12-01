"""Cancellable subprocess batches, independent of Tk and proof semantics."""
import os
from pathlib import Path
import shlex
import signal
import subprocess
import threading


class ProcessBatch:
    def __init__(self, cwd, kill_delay=1.5):
        self.cwd = Path(cwd)
        self.kill_delay = kill_delay
        self.cancelled = threading.Event()
        self.lock = threading.Lock()
        self.process = None
        self.kill_timer = None

    @staticmethod
    def _signal(process, force=False):
        try:
            if os.name == "posix":
                os.killpg(process.pid, signal.SIGKILL if force else signal.SIGTERM)
            elif process.poll() is None:
                process.kill() if force else process.terminate()
        except ProcessLookupError:
            pass

    def cancel(self):
        self.cancelled.set()
        with self.lock:
            process = self.process
            if process is not None and self.kill_timer is None:
                self._signal(process)
                self.kill_timer = threading.Timer(self.kill_delay, self._signal, (process, True))
                self.kill_timer.daemon = True
                self.kill_timer.start()

    def run(self, commands, run_dir, emit):
        outcome = {"state": "completed", "returncodes": [], "error": None}
        process = None
        try:
            if not commands:
                raise ValueError("A run must contain at least one command")
            Path(run_dir).mkdir(parents=True, exist_ok=True)
            with (Path(run_dir) / "gui.log").open("w", encoding="utf-8") as log:
                def write(text):
                    log.write(text)
                    log.flush()
                    emit("text", text)

                for index, command in enumerate(commands, start=1):
                    if self.cancelled.is_set():
                        break
                    write(f"[{index}/{len(commands)}] {shlex.join(command)}\n")
                    with self.lock:
                        if self.cancelled.is_set():
                            break
                        process = subprocess.Popen(
                            command, cwd=self.cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, encoding="utf-8", errors="replace", bufsize=1,
                            start_new_session=(os.name == "posix"),
                            env=dict(os.environ, PYTHONUNBUFFERED="1"))
                        self.process = process
                    emit("job", (index, len(commands)))
                    with process.stdout:
                        for line in process.stdout:
                            write(line)
                    code = process.wait()
                    outcome["returncodes"].append(code)
                    write(f"Process exit code: {code}\n\n")
                    with self.lock:
                        self.process = None
                    emit("job_done", (index, len(commands)))
                    if code:
                        outcome["state"] = "failed"
                        break
        except Exception as exc:
            outcome.update(state="failed", error=f"{type(exc).__name__}: {exc}")
            emit("text", f"Run failed: {outcome['error']}\n")
        finally:
            if process is not None:
                # Reap the immediate child even after log/read failures. Killing
                # the process group also releases stdout held by descendants.
                if process.poll() is None:
                    self._signal(process, force=True)
                process.wait()
            with self.lock:
                self.process = None
            if self.kill_timer is not None:
                self.kill_timer.cancel()
            if self.cancelled.is_set() and outcome["error"] is None:
                outcome["state"] = "cancelled"
            emit("finished", outcome)
        return outcome
