import sys,pickle
from pathlib import Path
from sympy import symbols,expand,Poly,Matrix,factor,cancel
from math import prod
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,S,La,Kap,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
q,t,Z=symbols('q t Z')
raw,_,_,_,ys=pickle.load(open('fast-q-exact-high.pkl','rb'))
source=(scope/'mf693-fast-q-frozen-source/low-jacobian.py').read_text()
source=source.replace("p0=Path(__file__).with_name('high.py')",f"p0=Path({str(scope/'mf693-fast-q-frozen-source/high.py')!r})")
source=source.replace('Out[n]=expand(sum(l0))','Out[n]=expand(sum(c*prod(x**j for x,j in zip(vs,e)) for e,c in out.items()))')
env={'__file__':str(scope/'mf693-fast-q-frozen-source/high.py')}
exec(source,env)
F,G=ys[2],ys[5]
late={v:0 for n,v in ys.items() if n not in (2,3,5)};late[Kap]=0
H={}
for n,r in raw.items():
    base=3 if n in (17,18,15) else 1
    z=[]
    for (a,b),c in Poly(r,W,S).terms():
        assert base-a-3*b>=0,(n,a,b)
        z.append(c*q**(base-a-3*b)*t**b)
    H[n]=expand(sum(z).subs(late,simultaneous=True))
low={n:p.subs(late,simultaneous=True) for n,p in env['Out'].items()}
pp={A:0,R:0,P:0,K:0,I:0,J:0,V:3*U/40,q:0,t:0,La:0,F:0,G:0,Z:0}
h0={k:v.subs(D,U/40,simultaneous=True) for k,v in H.items()}
l0={k:v.subs(D,U/40,simultaneous=True) for k,v in low.items()}
at=lambda r:cancel(r.subs(pp,simultaneous=True))
unk=(R,K,I,J,V,t)
ps=(A,P,q,La,F,G,Z)
rows=[l0[6],h0[19],l0[10]-Z*l0[9],l0[3],h0[23],h0[18]]
M=Matrix([[at(r.diff(v)) for v in unk] for r in rows]); Mi=M.inv(method='DM')
print('MF754_LUNIT_TWOFIFTHS_SUBDET',factor(M.det()),flush=True)
st1=list(map(factor,-Mi*Matrix([sum(at(r.diff(v))*v for v in ps) for r in rows])))
ee=symbols('ee');s1={**{v:ee*v for v in ps},**{v:pp[v]+ee*a for v,a in zip(unk,st1)}}
j=lambda r,n:factor(expand(r.subs(s1,simultaneous=True)).coeff(ee,n))
st2=list(map(factor,-Mi*Matrix([j(r,2) for r in rows])))
print('MF754_LUNIT_TWOFIFTHS_FIRST',st1,flush=True)
for n,r in [('h17',h0[17]),('h15',h0[15]),('l5',l0[5]),('l11',l0[11]),('l9',l0[9]),('l7',l0[7])]:
 z=factor(j(r,2)+sum(at(r.diff(v))*a for v,a in zip(unk,st2)))
 print('MF754_LUNIT_TWOFIFTHS_REMAINDER',n,j(r,1),z,flush=True)
