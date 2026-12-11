#!/usr/bin/env python3
"""Stream a public setup tarball, retain small metadata, inventory all sizes.

No proving-key payloads or compressed tarball are saved. The default archive
is Poseidon1 and cannot substitute for the registered Poseidon2 setup. Its
geometry is a storage planning reference only. SHA-256 authenticates this
observed transfer; it is not an independently published archive digest.
"""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import shutil
import tarfile
import time
import urllib.request


class MeasuredReader:
    def __init__(self, stream, limit, url):
        self.stream, self.limit, self.url = stream, limit, url
        self.etag = stream.headers.get('ETag')
        self.bytes, self.hash, self.last = 0, hashlib.sha256(), 0

    def read(self, size=-1):
        for attempt in range(4):
            try:
                chunk = self.stream.read(size)
                break
            except OSError:
                if attempt == 3: raise
                self.stream.close()
                headers={'User-Agent':'monad-zisk-rebuild/1', 'Range':f'bytes={self.bytes}-'}
                if self.etag: headers['If-Match']=self.etag
                self.stream=urllib.request.urlopen(urllib.request.Request(self.url,headers=headers),timeout=90)
                if self.stream.status!=206 or not self.stream.headers.get('Content-Range','').startswith(f'bytes {self.bytes}-'):
                    raise ValueError('server did not honor exact stream resume')
                print(json.dumps({'resumed_at_compressed_byte':self.bytes}),flush=True)
        self.bytes += len(chunk)
        if self.bytes > self.limit:
            raise ValueError("compressed input exceeded declared bound")
        self.hash.update(chunk)
        if self.bytes - self.last >= 128 * 1024 * 1024:
            print(json.dumps({"compressed_bytes_read": self.bytes}), flush=True)
            self.last = self.bytes
        return chunk


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--url", default="https://storage.googleapis.com/zisk-setup/zisk-provingkey-1.3.1-alpha.tar.gz")
    parser.add_argument("--compressed-bytes", type=int, default=5099129502)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    request = urllib.request.Request(args.url, headers={"User-Agent": "monad-zisk-rebuild/1"})
    started = time.time()
    records, total, metadata, aliases = [], 0, [], []
    with urllib.request.urlopen(request, timeout=90) as response:
        measured = MeasuredReader(response, args.compressed_bytes, args.url)
        with tarfile.open(fileobj=measured, mode="r|gz", bufsize=1024*1024) as archive, (args.output / "members.jsonl").open("w", encoding="utf-8") as log:
            for member in archive:
                record = {"name":member.name, "bytes":member.size, "type":member.type.decode("ascii", errors="replace"), "linkname":member.linkname}
                records.append(record)
                log.write(json.dumps(record)+"\n")
                log.flush()
                if member.isfile(): total += member.size
                wanted = member.name.endswith((".starkinfo.json", ".globalInfo.json", ".verifierinfo.json", ".verkey.json"))
                if member.islnk() and wanted:
                    aliases.append(record)
                if member.isfile() and wanted:
                    if member.size > 64*1024*1024: raise ValueError("unexpectedly large metadata")
                    parts = PurePosixPath(member.name).parts
                    if member.name.startswith('/') or '..' in parts: raise ValueError("unsafe metadata path")
                    data = archive.extractfile(member).read()
                    destination = args.output / 'metadata' / Path(*parts)
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    destination.write_bytes(data)
                    metadata.append({**record, "sha256":hashlib.sha256(data).hexdigest()})
        # Consume the gzip trailer / HTTP tail to give a whole-object digest.
        while measured.read(1024*1024): pass
    while aliases:
        pending=[]
        for record in aliases:
            source_parts=PurePosixPath(record['linkname']).parts
            target_parts=PurePosixPath(record['name']).parts
            if any('..' in p or (p and p[0]=='/') for p in (source_parts,target_parts)):
                raise ValueError('unsafe metadata alias path')
            source=args.output/'metadata'/Path(*source_parts)
            destination=args.output/'metadata'/Path(*target_parts)
            if not source.is_file():
                pending.append(record)
                continue
            destination.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(source,destination)
            metadata.append({**record,'sha256':hashlib.sha256(destination.read_bytes()).hexdigest()})
        if len(pending)==len(aliases): raise ValueError(f'unresolved metadata aliases: {pending}')
        aliases=pending
    result = {"schema":"zisk-public-setup-stream-inventory-v1", "url":args.url,
              "compressed_bytes":measured.bytes, "sha256":measured.hash.hexdigest(),
              "uncompressed_file_bytes":total, "member_count":len(records),
              "metadata":metadata, "elapsed_seconds":time.time()-started,
              "accepted_poseidon2_fixture":False, "consttrees_in_published_archive":False}
    (args.output / 'inventory.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in result.items() if k!='metadata'}),flush=True)


if __name__ == '__main__': main()
