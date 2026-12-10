"""Audit the true boundary 2 sigma=e, including the L=-1 pivot change."""
from pathlib import Path
p=Path(__file__).resolve().parent
up=p/'mf645-y-square-strict-reversed-weight.py'
s=up.read_text().split('root={P:0')[0].replace('Path(__file__).resolve().parent','p')
exec(compile(s,str(up),'exec'))
# The feedback effect is Hensel-corrected to o(2m) in the proof;
# keep its presence only for the all-parameter zero baseline.
root={P:0,K:0,I:0,J:0,R:0,q:0,t:0,G:0,V:0}
root[V]=factor(-F[0].subs(root)/F[0].coeff(V).subs(root))
assert all(factor(f.subs(root))==0 for f in F)
F=[f.subs(gg,0) for f in F]
dep=[V,q,t,I,J,R]
p0,k0=symbols('p k')
def jets(rows,targets,sl):
    D=Matrix([[factor(F[j].diff(u).subs(root)) for u in dep] for j in rows])
    M=Matrix([[factor(F[i].diff(u).subs(root)) for u in dep] for i in targets])
    JJ=Matrix([[factor(F[i].diff(u).subs(root)) for u in (P,K)] for i in range(len(F))])
    r=JJ.extract(list(targets),[0,1])-M*D.inv()*JJ.extract(rows,[0,1])
    assert all(factor(x)==0 for x in r)
    d=D.det().subs(sl)
    print("exact leading Jacobian determinant",factor(d),flush=True)
    D=D.subs(sl);M=M.subs(sl);JJ=JJ.subs(sl)
    sel=[i for i in rows]
    V1=Matrix.vstack(-D.inv()*JJ.extract(sel,[0,1])*Matrix([p0,k0]),Matrix([p0,k0]))
    Fnew=[f.subs(sl) for f in F]
    root0={k:(v.subs(sl) if hasattr(v,'subs') else v) for k,v in root.items()}
    a=Matrix([factor(f.diff(G).subs(root0)) for f in Fnew])
    h=Matrix([expand((V1.T*hessian(f,dep+[P,K]).subs(root0)*V1)[0]/2) for f in Fnew])
    tau=[factor(x) for x in a.extract(list(targets),[0])-M*D.inv()*a.extract(sel,[0])]
    jet=[factor(x) for x in h.extract(list(targets),[0])-M*D.inv()*h.extract(sel,[0])]
    v=[factor(x) for x in JJ[5,:]-Matrix([[factor(Fnew[5].diff(u).subs(root0)) for u in dep]])*D.inv()*JJ.extract(sel,[0,1])]
    print("tau and quadratic normals",tau,jet,"extra low11 slope",v,flush=True)
    return d,tau,jet,v

early={U:0,Z:0,T:0}
d,tau,h,v=jets([0,1,3,6,7,9],(2,4,10),early)
assert factor(d/ (B**3*(L+1)**2)).is_nonzero
assert expand(tau[0]-(-15*L**2+10*L+3))==0 and h[0]==0
assert all(factor(x-y)==0 for x,y in zip(v,[-8*A*B*(3*L-7),-12*A*B*(L+1)]))
q4=27*L**4-54*L**3-54*L**2+162*L-65
q8=1944*L**8-4212*L**7-2538*L**6+11799*L**5-5130*L**4-4986*L**3+1598*L**2+2447*L-826
u=cancel(15*(L+1)*h[1])
w=cancel(3*(L+1)*h[2]/(2*B))
assert not (u.free_symbols|w.free_symbols)&{A,B}
assert factor(u.subs({p0:1,k0:(14-6*L)/(3*(1+L))})-200*q4/(3*(1+L)**2))==0
assert expand(resultant(u.subs(p0,1),w.subs(p0,1),k0)-1800*q4*q8)==0
assert Poly(gcd(u.subs({p0:0,k0:1}),w.subs({p0:0,k0:1})),L).degree()==0
for poly,pr,degs in [(q4,11,[4]),(q8,13,[2,2,4])]:
 z=Poly(poly,L,modulus=pr)
 assert z.degree()==Poly(poly,L).degree()
 c,fs=z.factor_list()
 a=Poly(c,L,modulus=pr)
 for f,e in fs:
  assert f.is_irreducible
  a*=f**e
 assert a==z and sorted(f.degree() for f,e in fs)==degs
 print("even polynomial degree menu",pr,degs,flush=True)

d,tau,h,v=jets([0,1,4,6,7,10],(2,3,9),{**early,L:-1})
assert factor(d/B**3).is_nonzero
assert tau[0]==-22 and h[0]==0
assert expand(h[1]+3*(2*p0+k0)**2)==0
assert expand(h[2]-B*(8*p0**2-12*p0*k0-3*k0**2))==0
print("MF25_Y_SQUARE_EQUALITY_BOTH_RECOVERY_CHARTS_646_OK",flush=True)
