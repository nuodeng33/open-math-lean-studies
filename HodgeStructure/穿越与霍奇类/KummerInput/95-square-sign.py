"""Direct 24-letter wedge check with fixed order a,eta,b,eta2,u,v."""

from pathlib import Path
if not __debug__:raise RuntimeError("optimization disabled")
exec((next(p for q in Path(__file__).resolve().parents for p in (q,q/'穿越与霍奇类') if (p/'nine_input.py').is_file() and (p/'eight-mixed.py').is_file())/'eight-mixed.py').read_text(encoding='utf8').split('for h in [0,1,2]')[0],globals())
from fractions import Fraction as F
m=[[{1<<(4*j+i):1} for i in range(4)]for j in range(6)]
a,eta,b,eta2,r,l=m
left=([sumof(c,d) for c,d in zip(a,r)],l)
right=(r,[sumof(c,d) for c,d in zip(b,l)])
units={0:1}
def pp(row):return prod(*row)
def series(rows,t):
 x,w=rows
 z=[ax(c,-t,d)for c,d in zip(x,w)]
 u=pp(z)
 v=pp(x if t==1 else w)
 c=ax(units,-8,v)
 return mul(ax(units,-2,u),c),mul(u,c),[mul(I,c)for I in ext(z)[1:7]]
def combine(A,B):
 q=mul(A,B)
 for j in range(8):
   i=4*(j//4)*2+j%4
   k=i+4
   letter=1<<(16+j)
   dual={1<<(k^1):(-1)**((j%4).bit_count())}
   factor=ax({1<<i:1},2,{letter:1})
   q=mul(q,ax(units,1,mul(factor,dual)))
   q={m:v for m,v in q.items() if m&letter}
 assert all(m>>16==255 for m in q)
 return {m&65535:v for m,v in q.items()}
E={};M={};ME=[]
for i in (1,-1):
 for j in (1,-1):
   L,p0,Q0=series(left,i)
   R,p1,Q1=series(right,j)
   o=combine(L,R)
   assert o[0]==128-64*i*j
   assert degree(o,2)==scale(48*(i-j),ax(P[7],-1,P[6]))
   assert combine(p0,R)[0]==combine(L,p1)[0]==-32+16*i*j
   E=sumof(E,o)
   print('sign vertex',i,j,'rank',o[0])
assert scale(4,E)==W
def marked(rows):
 h,k=rows
 A1,p1,Q1=series(rows,1);A2,p2,Q2=series(rows,-1)
 return scale(F(1,2),sumof(A1,A2)),[
    sumof(mul(ext(h)[j],ext(k)[0]),mul(ext(h)[0],ext(k)[j]))
    for j in range(1,7)]+[scale(4,ax(pp(h),-1,pp(k))),
    ax(pp([sumof(x,y) for x,y in zip(h,k)]),-1,pp([ax(x,-1,y)for x,y in zip(h,k)]))]
L0,X=marked(left)
R0,Y=marked(right)
for k in range(8):
 M=combine(X[k],R0)
 assert scale(4,M)==V[k]
 Rdual={h:v*(-1)**(h.bit_count()//2+1)for h,v in Y[k].items()}
 both=sumof(M,combine(L0,Rdual))
 assert scale(2,both)=={h:v for h,v in V[k].items()if h.bit_count()%4==2}
 ME.append(combine(X[k],Rdual))
Dmark=sumof(*[scale(1 if i<3 else -1,Z)for i,Z in enumerate(ME)])
assert Dmark[0]==-256 and all(h.bit_count()%4==0 for h in Dmark)
print('PASS independent 24-letter ranks, signed edges, full W, left columns, doubled columns and surface charge')
