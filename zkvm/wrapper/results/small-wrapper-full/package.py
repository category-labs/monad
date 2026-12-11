"""Package the frozen sources and exact runner into an incoming directory."""
import gzip, hashlib, json, tarfile
from pathlib import Path
root = Path(__file__).resolve().parent
names = ["sources.tar.gz","source-files.sha256","archive.sha256","source-audit.json","snapshot.py","package.py","run-full.sh","check_inputs.py","check_run.py","export_reports.py","README.md"]
def sha(file): return hashlib.sha256(file.read_bytes()).hexdigest()
for name in names: assert (root / name).is_file(), name
(root / "package-files.sha256").write_text("".join(sha(root/name)+"  incoming/"+name+"\n" for name in names),newline="\n")
with (root / "incoming.tar.gz").open("wb") as raw:
    with gzip.GzipFile(filename="",mode="wb",fileobj=raw,mtime=0) as compressed:
        with tarfile.open(fileobj=compressed,mode="w") as archive:
            for name in names + ["package-files.sha256"]:
                info = archive.gettarinfo(root/name,arcname="incoming/"+name)
                info.uid=info.gid=0;info.uname=info.gname="";info.mtime=0;info.mode=0o644
                with (root/name).open("rb") as stream: archive.addfile(info,stream)
(root / "incoming.sha256").write_text(sha(root/"incoming.tar.gz")+"  incoming.tar.gz\n",newline="\n")
print(json.dumps({"incoming_bytes":(root/"incoming.tar.gz").stat().st_size,"incoming_sha256":sha(root/"incoming.tar.gz"),"execution_status":"prepared; not executed"}))
