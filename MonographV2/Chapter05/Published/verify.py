#!/usr/bin/env python3
"""Recheck the exact public Lean inputs and theorem links from Chapter 5."""
from pathlib import Path
import json,hashlib,csv,sys
base=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_text(encoding='utf8'))
def fail(condition,msg):
 if not condition:raise ValueError(msg)
def verify(monograph):
 manifest=read(base/'published-inputs.json')
 receipts={}
 for name,row in manifest['receipts'].items():
    p=monograph/name
    fail(sha(p)==row['sha256'],name)
    f=read(p)
    fail(str(f['trust'])=='0' and f['lean']==manifest['lean'] and f['mathlib']==manifest['mathlib'],name)
    fail(set(f['axioms'])<={'propext','Classical.choice','Quot.sound'},name)
    receipts[name]=f
 for n,row in manifest['sources'].items():
    p=monograph/row['path']
    f=receipts[row['receipt']]
    dig=sha(p)
    fail(dig==row['sha256'],str(p))
    table=f['sha256'] | f.get('upstream_sha256',{})
    fail(dig in (table.get(n),table.get(n.replace('.','/')+'.lean')),n)
    fail(n in f['replayed']+f.get('upstream_replayed',[]),n)
    fail(all(d in manifest['sources'] for d in row['imports']),n+' direct imports')
 for name,row in manifest['declarations'].items():
    f=monograph/name
    fail(sha(f)==row['sha256'],name)
    with f.open(encoding='utf8') as stream:
        allrows={(r['module'],r['declaration']):r for r in csv.DictReader(stream,delimiter='\t')}
    for claim in row['claims']:
        k=(claim['module'],claim['declaration'])
        h=allrows[k]
        fail(h['line']==str(claim['line']),k)
        fail(set(h['axioms'].split(','))-{''}<={'propext','Classical.choice','Quot.sound'},k)
 print('Verified',len(manifest['sources']),'source identities,',len(receipts),'historical audits and',sum(len(r['claims']) for r in manifest['declarations'].values()),'named theorem links.')
if __name__=='__main__':
 fail(len(sys.argv)==2,'Pass the path of the matching Monograph source directory.')
 verify(Path(sys.argv[1]).resolve())
