from pathlib import Path
from sympy import *
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
p=Path(__file__).resolve().parent
src=p/'mf579-simultaneous-quad-branch-membership.py'
s=src.read_text()
z=s[:s.index('# t-linear degree2')]
z=z.replace('deg,3)','deg,6)').replace('sum(dr)>3','sum(dr)>6')
z=z.replace('Y[j]:{2:A*U,3:Hh*Z,5:A*Hh*T}.get(j,0)','Y[j]:0')
z=z.replace('y2,y3,y5=ar*f2,hr*f3,ar*hr*f5','y2,y3,y5=R.zero,R.zero,R.zero')
z+="\ndef same(a,b): assert expand(a-b)==0\n"
z+=s[s.index('v0=3*K+3*L-18*Pp-2*S0+22*X',s.index('from itertools import combinations')):s.index('lv=-2*Pp')]
z=z.replace('res0=dict.fromkeys((U,Z,T),0)','res0=dict.fromkeys((U,Z,T),0)')
z=z.replace('def ang(f,k):','res0=dict.fromkeys((U,Z,T),0)\ndef ang(f,k):')
__file__=str(src)
exec(compile(z,str(src),'exec'))
E=symbols('E')
B2={U:0,Z:0,T:0}
# Natural degree counts q with weight 1, and b with weight 3.
natural={Pp:1,Rr:2,L:1,K:1,I:2,J:2,V:1,q:1,W:2,X:1,S0:1,Bb:3}
def support(f):
 return {sum(natural[v]*i for v,i in zip(natural,idx)) for idx,c in Poly(f.subs(B2),*natural).terms() if c}
for n,j in [(23,1),(19,2),(17,3),(18,3),(15,3)]: assert support(Gs[n])=={j}
for n,j in [(11,4),(7,5),(9,5),(10,5),(5,6),(6,6),(3,6)]: assert support(Ls[n])=={j}
print("weighted support high 1,2,3,3,3 low 4,5,5,5,6,6,6",flush=True)
adm={X:E,S0:S0*E,Pp:Pp*E,K:K*E,L:L*E,V:v0.subs(X,1)*E,
     I:(oth.subs(X,1)+3*Rr)*E**2,J:(eps.subs(X,1)+3*Rr)*E**2,
     W:W*E**2,Rr:Rr*E**2,q:0}
def ext(f,j,adm):
 from functools import lru_cache
 f=f.subs(B2)
 polys=[{i[0]:c for i,c in Poly(adm[v],E).terms() if c} for v in vars0]
 def mul(a,b):
    out={}
    for i,c in a.items():
        for k,d in b.items():
            if i+k<=j: out[i+k]=out.get(i+k,0)+c*d
    return out
 @lru_cache(None)
 def power(i,k):
    out={0:1}
    for _ in range(k): out=mul(out,polys[i])
    return out
 terms=[]
 for es,c in Poly(f,*vars0).terms():
    t={0:1}
    for i,k in enumerate(es):
        if k: t=mul(t,power(i,k))
        if not t: break
    if j in t: terms.append(c*t[j])
 return expand(sum(terms))

Q2=-ext(Ls[11]-Bb*Gs[23],2,adm)/(80*Bb)
adm[q]=Q2*E**2
V2=-ext(Gs[23],2,adm)/2
adm[V]+=V2*E**2
J3=-ext(Ls[9],3,adm)/(2*Bb)
I3=ext(Ls[7],3,adm)/(4*Bb)-J3
adm[I]+=I3*E**3
adm[J]+=J3*E**3
assert all(ext(f,j,adm)==0 for f,j in [(Gs[23],2),(Ls[11]-Bb*Gs[23],2),(Ls[9],3),(Ls[7],3)])
base=[Q]+H+O
raw=[Gs[19]]+[Gs[i] for i in (17,18,15)]+[Ls[i] for i in (5,6,3)]
for f,g,j in zip(raw,base,[2]+[3]*6):
 assert expand(ext(f,j,adm)/(Bb if f in raw[4:] else 1)-g)==0
assert all(expand(ext(f,j,adm))==0 for f,j in zip(raw,[3]+[4]*6))
assert all(t==0 for t in [Q2,V2,I3,J3])
Q3=-ext(Ls[11]-Bb*Gs[23],3,adm)/(80*Bb)
adm[q]=expand(Q3)*E**3
V3=-ext(Gs[23],3,adm)/2
adm[V]+=expand(V3)*E**3
J4=-ext(Ls[9],4,adm)/(2*Bb)
I4=ext(Ls[7],4,adm)/(4*Bb)-J4
adm[I]+=expand(I4)*E**4
adm[J]+=expand(J4)*E**4
assert all(ext(f,j,adm)==0 for f,j in [(Gs[23],3),(Ls[11]-Bb*Gs[23],3),(Ls[9],4),(Ls[7],4)])
diffs=[expand(ext(f,j,adm)/(Bb if i>=4 else 1)) for i,(f,j) in enumerate(zip(raw,[4]+[5]*6))]

assert diffs == [0]*7
print("verified both preceding vanishing layers",flush=True)
Q4=-ext(Ls[11]-Bb*Gs[23],4,adm)/(80*Bb)
adm[q]+=expand(Q4)*E**4
V4=-ext(Gs[23],4,adm)/2
adm[V]+=expand(V4)*E**4
J5=-ext(Ls[9],5,adm)/(2*Bb)
I5=ext(Ls[7],5,adm)/(4*Bb)-J5
adm[I]+=expand(I5)*E**5
adm[J]+=expand(J5)*E**5
assert all(ext(f,j,adm)==0 for f,j in [(Gs[23],4),(Ls[11]-Bb*Gs[23],4),(Ls[9],5),(Ls[7],5)])
diffs=[expand(ext(f,j,adm)/(Bb if i>=4 else 1)) for i,(f,j) in enumerate(zip(raw,[5]+[6]*6))]

for tag,F in zip(['H19','H17','H18','H15','L5','L6','L3'],diffs):
 assert Bb not in expand(Bb*F).free_symbols
 print(tag,'sextic correction numerator terms',len([a for a in Add.make_args(F) if a]),flush=True)
print("MF25_SIMULTANEOUS_RESCALED_WEIGHT_GAP_622_OK",flush=True)
