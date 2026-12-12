"""A square16. Allow poles of the normalized octic and degree-twelve flag.
The two coefficients of the fifth-gate quartic are integral, K has a pole.
All identities are checked over QQ. No basis solver required.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'a_exchange'/'boundary_chart'))
from model import forms
from polynomial import minus, times, mul, div, residue, plus

E,nm=forms(False,True)
ctx=E[0].context()
K,u,w,l,g,b,a,*z=ctx.gens()
zero=ctx.constant(0)
one=ctx.constant(1)
S=z[:15]+[zero,one]
R=[zero]*3+z[15:]
e=[zero,b,a,zero,one]
Z,Brem=div(S,mul(e,e))
D,Mrem=div(S,e)
T=residue(S,mul(e,mul(e,e)))
B=Brem[7]
M=Mrem[3]
A=residue(mul(e,R),S)/2
p=S[14]-4*a
q=S[13]-4*b
L=T*l-K*B/2-R[15]/2
for j in [0,1,2,4]:
    Z[j]=D[j]=zero


def division():
    assert 4*T==3*p*q-3*S[14]*S[13]+4*S[11]
    assert D[7]==Z[3]+Z[6]*D[9]+Z[5]*D[10]-2*Z[6]*Z[5]
    assert D[10]==S[14]-a and D[9]==S[13]-b
    assert Z[6]==S[14]-2*a and Z[5]==S[13]-2*b
    # C-Z has coefficients c,d at 6,5 and (q+b)c+(p+a)d+2cd at 3.
    c,d=K,u
    assert D[7]-(Z[6]+c)*D[9]-(Z[5]+d)*D[10]+2*(Z[6]+c)*(Z[5]+d)==Z[3]+(q+b)*c+(p+a)*d+2*c*d
    Un=minus(times(K,D),times(l,Z))
    Un[6]+=u
    Un[5]+=w
    Un[3]+=L+b*u+a*w
    J,rem=div(mul(Un,Un),S)
    Q=[zero]*5
    Q[4]=g
    for j,c in [(2,a),(1,b)]:
        Q[j]=c*g+K**3*(S[12+j]-4*c)/8-rem[12+j]/2-K*R[12+j]/2
    sh=times(one/2,J)
    sh[0]+=g-K**3/8
    Hu=plus(times(K,Un),Q)
    r=plus(minus(minus(times(K**3,R),times(2*K*K,mul(S,sh))),times(K,mul(sh,sh))),mul(Hu,Hu))
    assert not any(r[13:])
    pi=lambda j:r[j]-D[j]*r[12]
    kk=(K*pi(8)+l*r[12])*(L-q*u-p*w)+2*u*w*r[12]
    f4=2*K*w*(pi(6)-Z[6]*pi(8))-kk
    f5=2*K*u*(pi(5)-Z[5]*pi(8))-kk
    f6=2*(u*(pi(3)-Z[3]*pi(8))-(L+b*u+a*w)*(pi(6)-Z[6]*pi(8)))
    global twin
    twin=2*(w*(pi(3)-Z[3]*pi(8))-(L+b*u+a*w)*(pi(5)-Z[5]*pi(8)))
    assert [r[11],pi(10),pi(9),pi(7),f4,f5-f4,f6]==[K**2*E[0],*[K*eq for eq in E[1:6]],E[6]]
    assert E[0]==2*u*w-T*l**2+(K*B+R[15])*l-T*K**3/4-M*K**2+2*A*K
    # The 15th entry fixes L before imposing it.
    Un[3]+=one
    assert div(mul(Un,Un),S)[1][15]==2*K-K*R[15]
    print('Seven equations and the unshifted square16 normalization verified.')


division()
ee=list(E)
ee[3]-=2*b*ee[1]+2*a*ee[2]
mix=ee[4]+g*(ee[3]+p*ee[2]-q*ee[1])/2
assert mix.degrees()[4]<=1


def groups(i):
    pp=ee[i] if i<7 else (mix if i==7 else twin)
    d=[2,3,3,3,5,5,5,5,5][i]
    pairs={}
    for m,c0 in pp.to_dict().items():
        n=d-sum(m[1:4])-2*m[4]
        h=m[0]
        assert n>=0 and 2*h<=3*n
        pairs.setdefault((n,h),{})[m]=c0
    return {k:ctx.from_dict(p0).subs({0:1}) for k,p0 in pairs.items()}


G=[groups(i0) for i0 in range(9)]


def highest():
    c0,c1,c2=[[dd.get(idx,zero) for dd in G] for idx in [(0,0),(2,3),(4,6)]]
    assert c0[:5]==[
        2*u*w-T*l*l,2*g*u+l**3*p-2*l*l*u,2*g*w+l**3*q-2*l*l*w,
        l*(2*T*g+2*l*l*p*q-3*l*(p*w+q*u)+4*u*w),
        -g*(T*g*l-2*T*l**3+g*(p*w-q*u)+l*l*(4*p*w+2*q*u)-8*l*u*w)]
    assert c1[:5]==[
        -T/4,3*l*p/4-u,3*l*q/4-w,3*(2*l*p*q-p*w-q*u)/4,
        -(g*(-2*T*l+p*w+2*q*u)-T*l**3+(5*p*w+q*u)*l*l-4*l*u*w)/2]
    assert not any(c2[:4]) and 8*c2[4]==-T*l+p*w+q*u
    assert 2*c0[7]==g*l*(4*T*l*l+2*l*l*p*q-13*l*p*w-5*l*q*u+20*u*w)
    assert 8*c1[7].derivative(4)==8*T*l+6*l*p*q-11*p*w-7*q*u
    assert c2[7]==c2[4]
    assert 4*c0[6].derivative(4).derivative(4).subs({3:0,2:0,1:1})==-16*T-16*a*q
    print('Scale bounds, high rows, g^2 elimination, middle and large heads verified.')

def top_sub(pp,U,W,LL,GG,T0):
    args=list(ctx.gens())
    args[1:5]=[U,W,LL,GG]
    args[18]+=T0-T
    return pp.compose(*args)


def large():
    args=(p*(1+g)/2,q*(1+g)/2,one,g,p*q*(1+2*g)/2)
    const=top_sub(G[4][0,0],*args)
    assert (const-5*p*q*g**2/2)%g**3==zero
    assert top_sub(G[4][2,3],*args).subs({4:0})==-3*p*q/4
    assert not top_sub(G[4][1,1],*args).subs({4:0})
    assert G[4][1,0]==(-l*l*g+g**2/2)*R[15]
    print('Large l: 5/2 and -3/4, vanishing at order K/l checked.')


def axis():
    assert G[1][1,1].subs({1:0,2:1,3:0,4:0})==1
    assert G[2][1,1].subs({1:1,2:0,3:0,4:0})==3*b-S[13]
    assert G[3][1,1].subs({1:1,2:0,3:0,4:0})==-T
    assert G[3][1,0]==-g*R[15]
    assert not G[4][1,1].subs({1:1,2:0,3:0,4:0})
    assert G[4][1,1].derivative(3).subs({1:1,2:0,3:0,4:0})==3*q
    assert not G[6][1,1].subs({1:1,2:0,3:0,4:0})
    assert not G[6][1,0].subs({1:1,2:0,3:0,4:0})
    # u is normalized to 1. Use formal q = c*l, with l of weight 1,
    # or l=o(sqrt(delta)) with q*l=o(delta).
    c=K
    def change(poly,qq):
        args=list(ctx.gens())
        args[1]=one
        args[20]+=qq-q
        args[18]+=3*a*(qq-q)
        return poly.compose(*args)
    def take(poly,weight):
        return ctx.from_dict({mm:v0 for mm,v0 in poly.to_dict().items()
                              if 2*mm[2]+mm[3]+2*mm[4]<=weight})
    assert take(change(G[3][0,0],c*l),3)==l*(2*T*g-3*c*l*l+4*w)
    assert take(change(G[6][0,0],c*l),4)==-2*T*g**2-4*T*g*l*l-2*c*l**4+4*l*l*w
    assert take(change(G[6][2,3],c*l),2)==-2*T*l*l+9*c*l*l/2-4*w
    assert not take(change(G[6][4,6],c*l),0)
    # The complementary equation is needed when w is normalized to 1.
    def change2(poly):
        args=list(ctx.gens())
        args[2]=one
        args[1]=w
        args[21]+=c*l-p
        args[18]+=3*b*(c*l-p)
        return poly.compose(*args)
    assert not G[8][1,1].subs({1:0,2:1,3:0,4:0})
    assert not G[8][1,0].subs({1:0,2:1,3:0,4:0})
    for key,degree in [((0,0),4),((2,3),2),((4,6),0)]:
        assert take(change2(G[8][key]),degree)==take(change(G[6][key],c*l),degree)
    for ii in [0,1,2,3,4,6]:
        assert (1,0) not in G[ii] or ii in (0,3,4,6)
    print('Both axes, including the disappearing q chart, verified.')


def critical():
    # Weight in K and u/K^2. The first coordinate is maximized first,
    # and the second bound applies to every monomial.
    leading=[]
    for ii,pp in enumerate(ee):
        dd=[3,5,5,5,8,8,8][ii]
        nn=[0,2,2,2,3,3,3][ii]
        part={}
        for mm,cc in pp.to_dict().items():
            a0,b0=mm[0]+2*mm[1]+mm[2]+mm[3]+3*mm[4],mm[1]-mm[2]+mm[4]
            assert a0<=dd and b0<=nn
            if a0==dd:
                part[(nn-b0,0,*mm[2:])]=cc
        hh=ctx.from_dict(part)
        args=list(ctx.gens())
        args[20]=3*b
        leading.append(hh.compose(*args))
    # Here K denotes K^2/u and w stands for the old u*w/K^3.
    e0,e1,e2,e3,e4,e5,e6=leading
    T0=T.compose(*args)
    assert 4*e0==8*w-T0
    assert e1==-K+2*g-3*a-p
    assert not e2 and 4*e3==-4*T0+3*b*K
    assert e4.derivative(3)==-3*b
    assert not e4.derivative(15) and not e4.derivative(14)
    assert e5.derivative(16)==-2 and not e5.derivative(14) and not e5.derivative(3)
    assert e6.derivative(14)==-2
    allowed={0,2,3,4,5,6,14,16,17,18,19,21}
    for hh in leading:
        assert all(j in allowed or val<=0 for j,val in enumerate(hh.degrees()))
    print('Critical u: leading bounds and S9,S7 label pivots verified.')


if __name__=='__main__':
    highest()
    large()
    axis()
    critical()
