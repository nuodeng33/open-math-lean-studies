from sympy import symbols,expand,Poly,Matrix,prod,factor,discriminant,cancel
import pickle
A,R,P,K,I,J,V,D,W,S,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
H,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
_,Lo=pickle.load(open('mf824-q-falls-low-D-fixed.pkl','rb'))
F,G=ys[2],ys[5]; Z=symbols('tilt_inverse')
late={z:0 for n,z in ys.items() if n not in (2,3,5)}
late[K0]=0
E={j:expand(f.subs(late,simultaneous=True)) for j,f in H.items()}
Lo={j:expand(f.subs(late,simultaneous=True)) for j,f in Lo.items()}
vs=(P,S,A,K,V,L)
zz={x:0 for x in vs}
assert all(expand(E[n].subs(zz,simultaneous=True))==0 for n in E)
Mn=Poly(E[19],*vs)
assert all(sum(m)>=2 for m,c in Mn.terms())
# All terms in the original H19 not belonging to this ideal have order >=8:
outside=expand(H[19].subs(zz,simultaneous=True))
wv={ys[2]:0,ys[3]:0,ys[5]:0,K0:4}
for k in range(4,13):
 if k==5:continue
 wv[ys[k]]=k-(3 if k%4==3 else 2 if k%4==2 else 5 if k%4==1 else 0)
assert wv[ys[9]]==4
for mon,c in Poly(outside,*wv).terms():
 assert sum(n*w for n,w in zip(mon,wv.values()))>=8

rows=[E[n] for n in (17,18,23,15)]+[Lo[7],Lo[10]-Z*Lo[9]]
unk=(A,K,I,J,V,P)
small=(R,L,W,S,F,G,Z)
z0={x:0 for x in unk+small}
M=Matrix([[g.diff(x).subs(z0,simultaneous=True) for x in unk] for g in rows])
md=factor(M.det())
assert expand(md-2160*B**2*(8*D-3*U))==0
d0=7*U/20
assert expand(md.subs(D,d0)+432*B**2*U)==0
rhs=Matrix([sum(g.diff(x).subs(z0,simultaneous=True)*x for x in small) for g in rows])
v=-M.inv()*rhs
assert all(expand(cancel(a.subs(D,d0))-b)==0 for a,b in zip(v,(-(L+6*S)/3,U*(L+6*S)/20,3*R,R*U/20,-U*(L+3*S)/6,S)))
f11=sum(Lo[11].diff(x).subs(z0,simultaneous=True)*x for x in unk+small)
i0=dict(zip(unk,v))
assert cancel(f11.subs(i0,simultaneous=True)-10*B*S*(8*D-3*U))==0
Q2=sum(c.subs(z0,simultaneous=True)*prod(x**n for x,n in zip(vs,es)) for es,c in Mn.terms() if sum(es)==2)
at=factor(Q2.subs({A:-L/3,K:U*L/20,V:-U*L/6,P:0,S:0,D:d0},simultaneous=True))
assert expand(at-4*U*L**2/5)==0
print('Q_FALLS_7OVER20_EXCEPTION_EXCLUDED',md,at,flush=True)
