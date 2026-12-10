from pathlib import Path
from sympy import *
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
p=Path(__file__).resolve().parent
src=p/'mf579-simultaneous-quad-branch-membership.py'
s=src.read_text()
s=s[:s.index('\nCO=')].replace('deg,3)','deg,4)').replace('sum(dr)>3','sum(dr)>4')
__file__=str(src)
exec(compile(s,str(src),'exec'))
import pickle
E=symbols('E')
B2={U:0,Z:0,T:0}
adm={X:E,S0:S0*E,Pp:Pp*E,K:K*E,L:L*E,V:v0.subs(X,1)*E,
     I:(oth.subs(X,1)+3*Rr)*E**2,J:(eps.subs(X,1)+3*Rr)*E**2,
     W:W*E**2,Rr:Rr*E**2,q:0}
def ext(f,j,adm):
 f=f.subs(B2)
 w=[min(ex[0] for ex,c in Poly(adm[v],E).terms()) if adm[v]!=0 else 1 for v in vars0]
 fi=Poly(f,*vars0)
 return expand(sum(c*prod(v**k for v,k in zip(vars0,ex)) for ex,c in fi.terms()
                    if sum(a*b for a,b in zip(ex,w))<=j).subs(adm,simultaneous=True)).coeff(E,j)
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
# The two lower readers and two low-series readouts all have zero next term.
for name,f in zip(("q2","V2","I3","J3"),(Q2,V2,I3,J3)):
 assert expand(f)==0
 print(name,"identically zero, b a free unit",flush=True)
for n,(f,g,j) in enumerate(zip(raw,base,[2]+[3]*6)):
 sc=Bb if n>=4 else 1
 assert expand(ext(f,j,adm)-sc*g)==0
 assert expand(ext(f,j+1,adm))==0
 print(("H19","H17","H18","H15","R5","R6","R3")[n],"first normalized correction identically zero",flush=True)
print("MF25_SIMULTANEOUS_CLEAN_QUARTIC_ZERO_620_OK",flush=True)
