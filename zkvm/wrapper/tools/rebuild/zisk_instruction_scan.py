#!/usr/bin/env python3
"""Record EVEX/AVX-512 instructions by symbol, without executing a binary.

Presence is not a portability failure: runtime-dispatched libraries include
optional implementations. Inspect each symbol's dispatch before concluding.
"""
import argparse
import json
import re
import subprocess

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('binary')
args=parser.parse_args()
process=subprocess.Popen(['objdump','-d',args.binary],stdout=subprocess.PIPE,text=True)
symbol='unknown'
found={}
for line in process.stdout:
    header=re.match(r'^[0-9a-f]+ <(.+)>:',line)
    if header: symbol=header.group(1)
    # objdump wraps long instruction bytes onto a continuation line. A line
    # with only bytes has no mnemonic column and is not another instruction.
    if len(line.split('\t')) >= 3 and (re.match(r'^\s+[0-9a-f]+:\s+62\s',line) or re.search(r'%zmm\d|%k[1-7]',line)):
        entry=found.setdefault(symbol,{'instructions':0,'first':line.strip()})
        entry['instructions']+=1
status=process.wait()
if status: raise SystemExit(status)
print(json.dumps({'binary':args.binary,'executed':False,'evex_symbols':found},indent=2))
