"""Time one comparison on Linux, keeping the kernel transcripts separate from timings."""
from datetime import datetime, timezone
import errno
import os
from pathlib import Path
import pty
import resource
import select
import re
from hashlib import sha256
import subprocess
import sys
import tempfile
import time


def tree_sample(pid):
    """Sample only the process tree started by this recorder, including bwrap."""
    seen = set()
    pending = [pid]
    rss = hwm = 0
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        proc = Path("/proc") / str(current)
        try:
            for line in (proc / "status").read_text().splitlines():
                if line.startswith("VmRSS:"):
                    rss += int(line.split()[1])
                if line.startswith("VmHWM:"):
                    hwm = max(hwm, int(line.split()[1]))
            for task in (proc / "task").iterdir():
                try:
                    pending.extend(map(int, (task / "children").read_text().split()))
                except OSError:
                    pass  # A worker can finish between samples.
        except OSError:
            continue
    return rss, hwm


def report(directory):
    raw = (directory / "comparator.log").read_bytes()
    # Exclude overwritten terminal progress, while retaining all complete lines.
    lines = [line.split(b"\r")[-1].decode("utf-8") for line in raw.split(b"\n")]
    plain = re.sub(r"\x1b\[[0-9;]*[A-Za-z]", "", "\n".join(lines))
    with (directory / "result.log").open("x", encoding="utf-8") as f:
        f.write(plain)
    return sha256(raw).hexdigest()


def main():
    if len(sys.argv) != 1 or sys.platform != "linux":
        raise SystemExit("Run python3 -B scripts/record_compare.py on Linux.")
    root = Path(__file__).resolve().parents[1]
    os.chdir(root)
    directory = Path(tempfile.mkdtemp(dir=".lake", prefix="kitaev-chiral-comparison-"))
    print("Comparison directory:", directory, flush=True)
    # A terminal makes each Lake announcement visible without buffering to exit.
    reader, writer = pty.openpty()
    env = dict(os.environ, TERM="dumb", NO_COLOR="1")
    with (directory / "comparator.log").open("xb") as out, \
            (directory / "times.log").open("x", encoding="utf-8") as record:
        start = time.monotonic()

        def stamp(line):
            now = datetime.now(timezone.utc).isoformat(timespec="milliseconds")
            print(f"{now} {time.monotonic()-start:10.3f} {line}", file=record, flush=True)

        def save(line):
            line = line.rstrip(b"\r\n")
            out.write(line + b"\n")
            out.flush()
            text = line.decode("utf-8", errors="replace")
            if "kernel" in text or text.startswith(("Exporting", "Comparing", "Building",
                    "Resolving", "Checking", "con-ron ", "error:", "Success")):
                stamp(text)

        stamp("start")
        try:
            job = subprocess.Popen(["./scripts/compare.sh"], stdout=writer, stderr=writer,
                                   stdin=subprocess.DEVNULL, env=env)
        finally:
            os.close(writer)
        chunk = b""
        total_rss = single_hwm = samples = 0
        due = time.monotonic()
        try:
            while True:
                if time.monotonic() >= due:
                    rss, hwm = tree_sample(job.pid)
                    total_rss = max(total_rss, rss)
                    single_hwm = max(single_hwm, hwm)
                    samples += 1
                    due = time.monotonic() + 0.5
                ready, _, _ = select.select([reader], [], [], max(0., due-time.monotonic()))
                if not ready:
                    continue
                try:
                    block = os.read(reader, 65536)
                except OSError as exc:
                    if exc.errno != errno.EIO:
                        raise
                    break
                if not block:
                    break
                chunk += block
                rows = chunk.split(b"\n")
                chunk = rows.pop()
                for row in rows:
                    save(row)
            if chunk:
                save(chunk)
        finally:
            os.close(reader)
        status = job.wait()
        stamp(f"samples={samples} sampled_max_tree_rss_kib={total_rss} "
              f"sampled_max_single_hwm_kib={single_hwm}")
        stamp(f"comparator.log SHA-256 {report(directory)}")
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        stamp(f"exit={status} user_s={usage.ru_utime:.3f} sys_s={usage.ru_stime:.3f} "
              f"max_kib={usage.ru_maxrss}")
    print((directory / "times.log").read_text(), end="")
    return status


if __name__ == "__main__":
    raise SystemExit(main())
