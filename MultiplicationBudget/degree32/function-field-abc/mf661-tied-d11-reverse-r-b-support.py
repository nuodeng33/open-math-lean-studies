from pathlib import Path
from functools import reduce
from sympy import Poly, QQ, cancel, expand, symbols, solve
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f)
s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
OJ=P(h*x**9+k*x**5+J*x)
QoJ,ZoJ=(-OJ*Q0).div(D)
QooJ,ZooJ=(-OJ*QoJ).div(D)
ZoooJ=(-OJ*QooJ).rem(D)
Rj=[ZoJ.nth(5)+2*h*Z0.nth(8),ZoJ.nth(9),ZooJ.nth(6)]+[ZoooJ.nth(j)+c*v for j,c in zip((11,7,3),Bv)]
assert Rj[1].subs({p:0,r:0,b:1,J:1},simultaneous=True)==2
base=[expand(z.subs({p:0,r:1,J:1},simultaneous=True)) for z in Rj]
assert base[:2]==[-6*b*k+h-3,-6*b*h+2*b-3*k]
assert expand(base[1].subs(h,3+6*b*k)+16*b+3*(12*b*b+1)*k)==0
x0=(3+4*b*b)/(1+12*b*b); y0=-16*b/(3*(1+12*b*b))
left=[cancel(f0.subs({h:x0,k:y0},simultaneous=True)) for f0 in base]
assert left[0]==left[1]==0 and cancel(left[4].diff(v)+3)==0
v0=solve(left[4],v)[0]
g=[Poly(cancel(f0.subs(v,v0)).as_numer_denom()[0],b,domain=QQ) for f0 in (left[2],left[3],left[5])]
assert reduce(lambda a,b:a.gcd(b),g).monic().as_expr()==b
assert x0.subs(b,0)==3 and y0.subs(b,0)==0 and v0.subs(b,0)==-20
print('exact low third-odd rows force b=k=0, v=-20 and h=3 when r=J=1',flush=True)

# Bound every q coefficient and q-free term by 3 sigma. For early even
# amplitudes, 2 sigma is merely a lower bound and is actually strict.
D0={2:(a,0,2),3:(h,0,1),4:(p,0,0),6:(l,0,2),7:(k,0,1),8:(r,0,0),
    9:(v,0,3),10:(i,0,2),11:(J,0,1),12:(b,0,0)}
V0={d[j]:c for j,c in D0.items()}
V0.update({Y[j]:(symbols('Y'+str(j)),j,0) for j in range(2,13)})
def leading(n):
    G=Poly(H[n].subs(d[5],D7exact),q,t)
    assert all(j0==0 and i0<=1 for i0,j0 in G.monoms())
    out={}
    for key,cc in G.terms():
        S0=0
        for ex,co in Poly(cc,*V0).terms():
            c,ss=[sum(vx[ii+1]*e1 for vx,e1 in zip(V0.values(),ex)) for ii in range(2)]
            assert min(c,c+ss-3)>=0,(n,key,ex,c,ss)
            if not c and ss==3:
                for vx,e1 in zip(V0.values(),ex):co*=vx[0]**e1
                S0+=co
        out[key]=expand(S0.subs({p:0,r:1,b:0,J:1,h:3,k:0,a:0,l:0,i:0,v:-20},simultaneous=True))
    return expand(sum(c*q**i0*t**j0 for (i0,j0),c in out.items()))
assert leading(19)==-1012*q and leading(23)==68
print('actual high19 excludes q poles, then high23 is 68 independent of t',flush=True)
print('MF25_TIED_D11_REVERSE_R_AND_B_SUPPORTS_EMPTY_661_OK',flush=True)
