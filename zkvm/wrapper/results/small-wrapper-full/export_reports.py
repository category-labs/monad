"""Export public proof samples, measurements and receipts; never raw witnesses."""
import hashlib, json, shutil, sys, tarfile
from pathlib import Path
root = Path(sys.argv[1]).resolve()
run = Path((root / "current-prove-run.txt").read_text().strip())
verify = Path((root / "current-verify-run.txt").read_text().strip())
summary = json.loads((root / "summary.json").read_text())
assert summary["execution_status"] == "completed" and summary["certification"] is False
records = [root / name for name in ["whir-test.log","outer-test.log","merkle-test.log","adapter-test.log","build.log","binaries.sha256","host.txt","input-audit.json","source-check.log","final-source-check.log","summary.json"]]
records += [run / name for name in ["prove-report.json","prove.time","prove.log"]]
records += [run / "output" / name for name in ["profile-0.json","profile-1.json"]]
records += [verify / name for name in ["manifest.json","ledger.json","profile.json","submission-0.bin","submission-1.bin","submission-full-0.bin","submission-full-1.bin"]]
for stem in ["verify-and-test-0","verify-1","verify-full-0","verify-full-1"]:
    records += [verify / (stem + suffix) for suffix in [".json",".log",".time"]]
out = root / "reports"
out.mkdir(exist_ok=True)
assert len({path.name for path in records}) == len(records)
for file in records:
    shutil.copyfile(file, out / file.name)
(out / "report-files.sha256").write_text("".join(hashlib.sha256((out / file.name).read_bytes()).hexdigest()+"  "+file.name+"\n" for file in records))
with tarfile.open(root / "reports.tar.gz", "w:gz") as archive:
    for file in sorted(out.iterdir()): archive.add(file, arcname=file.name)
print(hashlib.sha256((root / "reports.tar.gz").read_bytes()).hexdigest()+"  reports.tar.gz")
