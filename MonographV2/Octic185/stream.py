#!/usr/bin/env python3
"""Stream exact JSONL candidate trace to bounded chunks, with disk guard.
Run as the consumer of trace.py stdout. No duplicate
trace retained; each stage/chunk gets exact SHA-256 and byte count.
"""
import sys,json,argparse,hashlib,shutil,os
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('outdir');p.add_argument('--max-bytes',type=int,default=20_000_000);p.add_argument('--min-free-mib',type=int,default=600);a=p.parse_args()
root=Path(a.outdir);root.mkdir(parents=True,exist_ok=True)
assert not list(root.glob('trace-*.jsonl')), 'Refusing overwrite; choose fresh output dir or verify prior trace.'
guard=a.min_free_mib*1024*1024;stage='prep';part=0;f=None;h=None;n=0;lines=0;manifest=[];complete=False
def close():
 global f,h,n,lines
 if f is None:return
 f.flush();os.fsync(f.fileno());path=Path(f.name);f.close()
 row=dict(file=path.name,bytes=n,lines=lines,sha256=h.hexdigest(),stage=stage)
 manifest.append(row);print(json.dumps(row,separators=(',',':')),file=sys.stderr,flush=True)
 f=None;h=None;n=0;lines=0
def start():
 global f,h
 path=root/f'trace-{stage}-{part:03d}.jsonl';f=path.open('xb');h=hashlib.sha256()
try:
 for line in sys.stdin.buffer:
  assert len(line)<=a.max_bytes
  r=json.loads(line)
  if r.get('kind')=='round':
   close();stage=f"round{r['round']:02d}";part=0
  if f is not None and n+len(line)>a.max_bytes:close();part+=1
  if shutil.disk_usage(root).free-len(line)<guard:
   raise RuntimeError('disk guard: less than requested free space')
  if f is None:start()
  f.write(line);h.update(line);n+=len(line);lines+=1
  if r.get('kind')=='complete':complete=True
finally:
 close()
 report=dict(complete=complete,files=manifest,total_bytes=sum(x['bytes']for x in manifest))
 with (root/'manifest.json').open('x') as g:json.dump(report,g,indent=2)
if not complete:raise RuntimeError('No actual complete record: partial candidate trace only')
print('COMPLETE',sum(x['bytes']for x in manifest),len(manifest),file=sys.stderr)
