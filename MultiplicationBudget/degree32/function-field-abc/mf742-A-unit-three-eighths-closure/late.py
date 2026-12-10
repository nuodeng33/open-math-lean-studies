from pathlib import Path
from sympy import symbols,Matrix,expand,cancel,factor
import sys,pickle
scope=Path(sys.argv[1])
A,R,P,K,I,J,V,D,W,q,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
t,Z=symbols('t Z')
raw,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
F,G=ys[2],ys[5]
source=(scope/'mf698-q-falls-generic/low.py').read_text()
source=source.replace("p0=Path(__file__).with_name('high.py')",f"p0=Path({str(scope/'mf698-q-falls-generic/high.py')!r})")
source=source.replace('if sum(e)-e[7]<=3','if sum(e)-e[7]-e[0]-e[6]<=2')
a={'__file__':str(scope/'mf698-q-falls-generic/high.py')}
exec(source,a)
low=a['Out']
h={**raw}
for n in (17,18,15): h[n]=expand(t*h[n].subs(W,0)+h[n].diff(W))
unk=(K,V,t,I,J,L,R)
ls=tuple(ys[n] for n in (4,6,7,9))+(K0,)
origin={D:3*U/8,P:0,K:0,V:A*U/8,t:0,I:0,J:0,L:0,R:0,q:0,K0:0,**{v:0 for n,v in ys.items() if n not in (2,3,5)}}
at=lambda z:expand(z.subs(origin,simultaneous=True))
rows=[h[19],h[23],h[18],low[7],low[10]-Z*low[9],4*h[17]+h[15],low[6]]
C=low[3]+5*B*h[17]
M=Matrix([[at(r.diff(v)) for v in unk] for r in rows])
Mi=M.inv(method='DM')
col=lambda v:Matrix([at(r.diff(v)) for r in rows])
P0=list(map(factor,-Mi*col(P)))
print('MF724_LATE_AXIS_FIRST',P0,flush=True)
coef=list(map(factor,Matrix([[at(C.diff(v)) for v in unk]])*Mi))
print('MF741_ADJOINT_LATE_RESPONSE',coef,flush=True)
pair=[(C,1)]+[(r,-c) for r,c in zip(rows,coef) if c!=0]
partials={}
for late0 in ls:
    rlate=cancel(sum(c*at(r.diff(late0)) for r,c in pair))
    partials[late0]=rlate
    print('MF741_PURE_LATE',late0,factor(rlate),flush=True)

assert all(v==0 for v in partials.values())
print('MF742_ALL_PURE_LATE_RESPONSES_ZERO',flush=True)
