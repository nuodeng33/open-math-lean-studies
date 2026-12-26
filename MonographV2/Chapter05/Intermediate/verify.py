"""Recheck the Chapter 5 supporting statements against a public Monograph tree."""
from pathlib import Path
from hashlib import sha256
import csv, json, re, sys

ROOT=Path(__file__).resolve().parent
ALLOW={'propext','Classical.choice','Quot.sound'}
LEAN='6be762c4573d467cf3159beda61a8e74cc269a36'
MATHLIB='58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'


def check(cond,name):
    if not cond:
        raise ValueError(str(name))


def digest(f):
    return sha256(f.read_bytes()).hexdigest()


def load(f):
    return json.loads(f.read_bytes())


def compare(monograph):
    for line in (ROOT/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        h,rel=line.split('  ',1)
        check(Path(rel).name==rel and digest(ROOT/rel)==h,rel)
    inventory=load(ROOT/'inputs.json')
    check(inventory['lean']==LEAN and inventory['mathlib']==MATHLIB,'pins')
    source=inventory['sources']
    audits={}
    for rel,h in inventory['audits'].items():
        f=monograph/rel
        check(digest(f)==h,rel+' byte identity')
        d=load(f)
        check(d['lean']==LEAN and d['mathlib']==MATHLIB and str(d['trust'])=='0',rel+' toolchain')
        check(set(d['axioms'])<=ALLOW,rel+' axioms')
        audits[rel]=d
    text={}
    for n,meta in source.items():
        f=monograph/meta['file']
        raw=f.read_bytes()
        ident=sha256(raw).hexdigest()
        check(meta['file'].removeprefix('Legacy4371/')==n.replace('.','/')+'.lean',n+' path')
        check(meta['sha256']==ident,n+' source')
        report=audits[meta['receipt']]
        table=report['sha256']|report.get('upstream_sha256',{})
        check(ident in (table.get(n),table.get(n.replace('.','/')+'.lean')),n+' provenance')
        check(n in report['replayed']+report.get('upstream_replayed',[]),n+' replay')
        txt=raw.decode('utf-8-sig')
        text[n]=txt.splitlines()
        body=re.sub(r'/-.*?-/',' ',txt,flags=re.S)
        body=re.sub(r'--.*','',body)
        imports=re.findall(r'^(?:public )?import (?:all )?([\w.]+)',body,re.M)
        deps=[m for m in imports if m.split('.')[0] not in ('Mathlib','Lean','Std','Init','Batteries','Aesop','Qq')]
        check(deps==meta['imports'] and set(deps)<=source.keys(),n+' complete import list')
    claims={}
    for rel,h in inventory['ledger'].items():
        f=monograph/rel
        check(digest(f)==h,rel+' byte identity')
        with f.open(encoding='utf8') as src:
            for item in csv.DictReader(src,delimiter='\t'):
                key=(item['module'],item['declaration'])
                check(key not in claims,key)
                claims[key]=item
    seen=set()
    def walk(n):
        if n not in seen:
            seen.add(n)
            for m in source[n]['imports']:
                walk(m)
    chosen=set()
    with (ROOT/'claims.tsv').open(encoding='utf8') as src:
        for claim in csv.DictReader(src,delimiter='\t'):
            n,name=claim['module'],claim['declaration']
            check((n,name) not in chosen,name+' duplicate')
            chosen.add((n,name))
            row=claims[n,name]
            check(row['line']==claim['line'] and row['axioms']==claim['axioms'] and source[n]['file']==claim['file'],name)
            check(set(row['axioms'].split(','))-{''}<=ALLOW,name+' axioms')
            line=text[n][int(claim['line'])-1]
            token=re.search(r'\b(?:lemma|theorem)\s+([\w.]+)',line)
            check(token and name.endswith('.'+token[1]),name+' statement line')
            walk(n)
    check(seen==set(source),'unlinked source')
    check(len(chosen)==inventory['count'],'claim count')
    print('Verified',len(chosen),'named statements,',len(source),'source and import records,',
          len(audits),'prior audit files and',len(inventory['ledger']),'declaration tables.')


if __name__=='__main__':
    check(len(sys.argv)==2,'pass the path to Monograph')
    compare(Path(sys.argv[1]).resolve())
