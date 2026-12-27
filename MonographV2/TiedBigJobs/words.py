"""Generate and verify the narrow words independently of Lean replay."""
from pathlib import Path
from hashlib import sha256
import json,re,lzma
HERE=Path(__file__).resolve().parent
WORDS='e206d45a0efb7070a0cad02a2b80d24cc24f81a04cebbcf9a5eeb49152c2711e'
ORIGINAL='cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425'
TAG={'002':(10,'au00g'),'003':(10,'au00r'),'020':(9,'mb00'),'028':(9,'nab00'),'041':(9,'pdb00')}
INPUT='TiedBig.Words'
NAMESPACE='MultiplicationBudget.BReflection.TiedBig'
def require(ok,why):
 if not ok:raise ValueError(why)
def digest(buf):return sha256(buf).hexdigest()
def pin(p,b):
 if p.exists():require(p.read_bytes()==b,'immutable '+str(p));return
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('xb')as f:f.write(b)
def destination(name):
 require(all(x.isidentifier()for x in name.split('.')),'module sequence')
 return Path(*name.split('.')).with_suffix('.lean')
def decode(raw,n,width):
 require(isinstance(raw,str)and re.fullmatch(r'0x[0-9a-f]+',raw),'word digits')
 z=int(raw,16);out={};last=-1
 while z:
  z,d=divmod(z,1<<width);v,c=divmod(d,16384)
  require(0<c<31 and last<v<1<<(5*n),'term order or range')
  out[tuple(v>>(5*i)&31 for i in range(n))]=c;last=v
 require(0<len(out)<=512,'raw width')
 return out
def parse(row,vs):
 terms={}
 for s in re.findall(r'[+-]?[^+-]+',row.strip().replace(' ','')):
  c=-1 if s.startswith('-')else 1
  powers=[0]*len(vs)
  for f in s.lstrip('+-').split('*'):
   if f.isdecimal():c*=int(f)
   else:
    v,sep,a=f.partition('^')
    powers[vs.index(v)]+=int(a)if sep else 1
  k=tuple(powers)
  terms[k]=(terms.get(k,0)+c)%31
 return {k:c for k,c in terms.items()if c}
def target(key):
 n=TAG[key][0]
 return f'(1 : MvPolynomial (Fin {n}) (ZMod 31)) ∈ rawIdeal 31 {n} 512 rows{key}'
def header(doc):
 out=['module','public import BReflection.TransferFamily','','/- Fixed 64-bit ReviewB input words for the five balanced systems. -/',
      '@[expose] public section','namespace '+NAMESPACE,'']
 for k,(n,label)in TAG.items():
  item=doc[k]
  require(item['n']==n and item['tag']==label and len(item['raw'])==n+2,'shape '+k)
  out.extend([f'/-- ReviewB {k}, {label}. -/',f'def rows{k} : List ℕ := [',',\n'.join('  '+x for x in item['raw'])+']',''])
 out+=['def Units : Prop :=',' ∧\n'.join('  '+target(k)for k in TAG),'','end '+NAMESPACE,'']
 return '\n'.join(out).encode('utf8')
def verify(raw,archive):
 require(digest(raw)==WORDS,'canonical narrow words')
 require(digest(archive)==ORIGINAL,'ReviewB bytes')
 doc=json.loads(raw);rows=json.loads(lzma.decompress(archive))
 require(list(doc)==list(TAG)and len(rows)==335,'complete inventory')
 summary={}
 for k,(n,name)in TAG.items():
  group,tag,txt,*_=rows[int(k)]
  require(group=='reflection_balanced_complete'and tag==name,'group '+k)
  vs,prime,text=txt.split('\n',2);vs=vs.split(',')
  require(prime=='31' and len(vs)==n,'field or variables '+k)
  terms=[parse(a,vs)for a in text.split(',')if a.strip()]
  expected=[decode(w,n,64)for w in doc[k]['raw']]
  require(terms==expected,'generator mismatch '+k)
  summary[k]=dict(row=digest(txt.encode('utf8')),n=n,tag=tag,count=len(terms),terms=sum(map(len,terms)),
     max_terms=max(map(len,terms)),variables=vs)
 return doc,summary
if __name__=='__main__':
 ch=HERE.parent.parent
 raw=(ch/'tied_big_words.json').read_bytes()
 archive=(ch/'original/ReviewB/bases.json.xz').read_bytes()
 doc,info=verify(raw,archive)
 text=header(doc);body=text.decode('utf8')
 for k,values in doc.items():
  mt=re.search(r'def rows'+k+r' : List ℕ := \[([^\]]+)\]',body)
  require(mt and [w.strip()for w in mt[1].split(',')]==values['raw'],'literal list '+k)
  tag='CF'if k in ('002','003')else 'NW'
  tp='Original.lean'if tag=='CF' else 'Prepare.lean'
  s=(ch/'src'/(tag+k)/tp).read_text(encoding='utf8')
  words=re.search(r'def orig : List ℕ := \[([^\]]+)\]',s)[1]
  require([decode(w.strip(),values['n'],64 if tag=='CF'else 80)for w in words.split(',')]==
          [decode(w,values['n'],64)for w in values['raw']],'old words '+k)
 print([(k,a['count'],a['terms'],a['max_terms'])for k,a in info.items()])
 pin(HERE/'tied_big_words.json',raw)
 path=HERE/'Lean'/destination(INPUT)
 pin(path,text);print(path,digest(text))
