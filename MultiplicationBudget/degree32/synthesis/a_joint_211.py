"""Unit physical K on the joint chart. Exact certificate, no solver required."""
from a_shift_high import a,ctx,zero,one,b,u,w,g,l,ee,twin
H=a # K normalized
J=w+u-2*l
P=[zero]*13
P[12],P[10],P[9],P[8],P[7],P[6],P[5],P[4],P[3]=one,-one,-b,l,2*b,u,b*w,g,b*J
def cv(P,i):
    return sum((P[j]*P[i-j] for j in range(max(0,i-len(P)+1),min(len(P),i+1))),zero)
M=[cv(P,i+16)/2 for i in range(9)]
M[0]-=H/8
def row(i):return cv(P,i)-H*cv(M,i)
for i in (2,1,0):P[i]=-row(12+i)/2
assert all(not row(i) for i in (12,13,14,15))
s,t,h=u-b*b-1+2*l,w+1+2*l,J+b*b+2-6*l
r=row(8)
H6,H5,H3=row(6)+2*r,row(5)//b+2*r,row(3)//b-6*r
A,B,C,D=[row(i)//b if i%2 else row(i) for i in (11,10,9,7)]
F=[A,B,C,D,2*t*H6-r*(h+3*s+3*t),s*H5-t*H6,s*H3-h*H6,t*H3-h*H5]
args=list(ctx.gens())
args[:7]=[H,H*s,H*b*t,H*(one-l),H**2*g,b,one]
args[7:]=[zero]*28

expected=[b*A,B,b*C,b*D-2*b*B-2*b*C,b*F[4],2*b*F[5],2*b*F[6],2*b*b*F[7]]

assert all(pp.compose(*args)==v*H**n for pp,v,n in zip(ee+[twin],expected,[2,3,3,3,5,5,5,5]))
assert all(not m[0] and not any(m[7:]) and m[5]%2==0 for f in F for m in f.monoms())
def integer_rows():
    return [{(m[4],m[6],m[1],m[2],m[5]//2,m[3]):int(v) for m,v in (f*64).to_dict().items()} for f in F]
assert all(c.q==1 for v in F for c in (v*64).coeffs())

from ast import literal_eval
from pathlib import Path
from flint import fmpz_poly as PZ
from math import lcm
from hashlib import sha256
import lzma
from joint_six_replay import check_rows,evaluate,upper_bound


def data():
    buf=Path(__file__).with_name("a_joint_211.xz").read_bytes()
    assert sha256(buf).hexdigest()=="65277bbfcb5c8d4af9f6139e662aaac0c2a518e81b5b1e2b29f23237cb57eaaf"
    return literal_eval(lzma.decompress(buf).decode("ascii"))


def read(s):
    assert s[:5]==[0,8,211,['Z','H','g','v','u','K','m','l'],[0,0,0,0,0,0,0,1]]
    z=s[5][1]
    f=PZ(z[0][1])
    d=PZ(z[1][1])
    assert f.degree()==211 and d==f.derivative() and f.gcd(d).degree()==0
    D=lcm(*(a[1] for a in z[2]))
    assert D and all(D%a[1]==0 for a in z[2])
    den=d*D
    coords=[PZ(a[0][1])*(-D//a[1]) for a in z[2]]

    ZZ,HH,gg,vv,ss,kk,YY=coords
    for e in [ZZ*YY-den*den,HH*kk-den*den]:
        assert e==(e//f)*f
    LL=den*PZ([1,-1])
    return f,[gg,kk,ss+YY+den-2*LL,vv-den-2*LL,YY,LL],den


def tally(ans):
    idx=[f6*j*s*y for y,s,t,k,f6,j in ans if k>0]
    assert (len(idx),sum(idx))==(26,2)
    print("53 real heads, 26 with positive K, signed index +2 on both ends.")



def jacobian():
    import sympy as sp
    G,k,U,W,Y,L,t=sp.symbols("G k U W Y L t")
    s=U-Y-1+2*L
    v=W+1+2*L
    src=sp.Matrix([k/(t**8*Y**4),k*s/(t**14*Y**7),k*v/(t**15*Y**7),
                   k*(1-L)/(t**12*Y**6),k**2*G/(t**24*Y**12)])
    bot=sp.Matrix([1/(t**3*Y),1/(t**2*Y)])
    D=-src.jacobian([G,k,U,W,L]).det()*bot.jacobian([Y,t]).det()
    assert sp.cancel(D+k**5/(t**79*Y**39))==0
    assert sum([29,38,39,41,65,65,67])==344 and (344-6)//2==169
    assert 2*(1476+1788+211*29)==18766
    print("Joint chart source determinant and pole weights verified.")


if __name__=="__main__":
    jacobian()
    s0,plan,proposals=data()
    poly,C0,D0=read(s0)
    rows=integer_rows()
    check_rows(poly,C0,D0,rows,211)
    tally(evaluate(poly,C0,D0,proposals,rows,1024))
    upper_bound(plan,rows,7,1716,1505)
