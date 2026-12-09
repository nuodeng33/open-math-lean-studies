"""Check actual low solutions on odd z fibers of the inactive chart."""
from pathlib import Path
from pickle import load,dump
p=Path(__file__).with_name('mf25-Wzero-inactive-low-obstruction.py').read_text()
exec(p[:p.index('out={}\nfor tag')])
raw,_,_=load(open('/tmp/mf25-Wzero-inactive-low-obstruction.pkl','rb'))
N=fmpq_poly(raw['row5'][0]).gcd(fmpq_poly(raw['row9'][0]))
out=[]
for f,e in N.factor()[1]:
 if f.degree()%2==0:continue
 one=fmpq_poly([1]);zero=fmpq_poly()
 def inv(x):
  d,u,_=x.xgcd(f);assert d.degree()==0
  return (u/d[0])%f
 def fld(x):
  return x.n*inv(x.d)%f
 pair=P if any(fld(x) for x in P) else Q1
 assert any(fld(x) for x in pair)
 O=build(*pair)
 A=[[fld(x) for x in row] for row in O]
 j=0;pix=[]
 for i in range(5):
  k=next((k for k in range(j,6) if A[k][i]),None)
  if k is None:continue
  A[k],A[j]=A[j],A[k]
  a=inv(A[j][i]);A[j]=[v*a%f for v in A[j]]
  for l in range(6):
   if l!=j and (x:=A[l][i]):A[l]=[(a-x*b)%f for a,b in zip(A[l],A[j])]
  pix.append(i);j+=1
 bad=any(not any(row[:5]) and row[5] for row in A)
 print('z degree',f.degree(),'first five rank',j,'inconsistent with F=1?',bad,flush=True)
 if not bad:
  out.append((list(f),[list(fld(x)) for x in pair],pix,[[list(x) for x in row] for row in A]))
dump(out,open('/tmp/mf25-Wzero-inactive-low-fibers.pkl','wb'))
