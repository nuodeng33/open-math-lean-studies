"""Corrected reflection equations. Both X² and X shifts are free."""
from pathlib import Path
from runpy import run_path
from fractions import Fraction as F
from flint import fmpq_mpoly_ctx
from quarter_jet import add,mul,scale,div


def sub(p,q):
    return add(p,scale(q,-1))


def section(Y,a,b,d,f,g,alpha):
    assert len(Y)==33 and Y[32]==1 and Y[31]==0
    z=Y[0]*0
    T=[z]*8+[d,b,a,z,Y[-1]]
    V=div(Y,mul(T,T))[0]
    T[7]=(V[3]+V[6]*(b-V[5])+V[5]*(a-V[6]))/3
    for i,goal in [(6,f),(5,g)]:
        V=div(Y,mul(T,T))[0]
        T[i]=(goal-div(T,V)[1][i])/3
    V=div(Y,mul(T,T))[0]
    W,L=div(T,V)
    A,B,k,l=V[6],V[5],W[2],W[1]
    h=V[3]-A*l-B*k+2*k*l
    P=div(sub(Y,mul(mul(T,T),V)),T)[0]
    T[3]=(P[11]-alpha*h)/2
    T[2]=P[10]/2
    T[1]=(P[9]-A*P[11])/2
    P=div(sub(Y,mul(mul(T,T),V)),T)[0]
    W,L=div(T,V)
    assert L[7]==0 and L[6]==f and L[5]==g
    assert P[11]==alpha*h and P[10]==0 and P[9]==A*P[11]
    return T,V,W,L,P,h


def rows(Y,a,b,d,f,g,alpha,t,u,c,s,r):
    """Eleven unknowns and eleven equations. s,r are the actual displacements."""
    T,V,W,L,P,h=section(Y,a,b,d,f,g,alpha)
    z=Y[0]*0
    A,B,k,l=V[6],V[5],W[2],W[1]
    D=add(T,scale(W,t),[c,r,s])
    U=[z,B-l,A-k,z,Y[-1]]
    C8=sub(V,add(scale(U,alpha),[u]))
    Q,R=div(Y,D)
    Dp,S=div(Q,C8)
    diff=sub(sub(Dp,D),scale(C8,alpha))
    assert all(not diff[i] for i in (3,5,6,7,8,9,10,11,12))
    assert S[7]==alpha*(L[3]-k*g-l*f)-(V[4]*P[11]-P[7])
    e2,e1=alpha*f-2*s,alpha*g-2*r
    Q0=div(Q,D)[1]
    assert Q0[10]==-alpha*f+e2 and Q0[9]==alpha*(A*h-g)+e1
    assert Q0[7]==alpha*(V[4]*h-L[3]-(A-k)*g-(B-l)*f)+B*e2+A*e1+S[7]
    return D,C8,[S[i] for i in (7,6,5,3)]+[
        R[i]-R[8]*(V+[z]*3)[i] for i in (11,10,9,7,6,5,3)]


def witness():
    src=run_path(str(Path(__file__).parent/'inputs'/'five-d'/'verify.py'))
    theta=[0]+src['SAMPLE'][1:]
    Y,D=src['circuit'](theta,True)
    Y,D=[list(map(F,pp)) for pp in (Y,D)]
    assert src['determinant'](src['dual_jacobian'](theta))%101==99
    inv=src['run'](theta,False)[0]
    assert inv['theta']==theta and inv['pivot']==32
    V,P,_=src['expand'](Y,D)
    W,L=div(D,V)
    f,g=L[6],L[5]
    h=V[3]-V[6]*W[1]-V[5]*W[2]+2*W[2]*W[1]
    alpha=P[11]/h
    assert (h,alpha,V[6],f,g,P[11],P[10],P[9])==(-5,1,5,-9,5,-5,7,-27)
    assert (P[10]+alpha*f,P[9]-alpha*(V[6]*h-g))==(-2,3)
    high=(D[10],D[9],D[8],f,g,alpha)
    T,V0,W0,*_=section(Y,*high)
    t=D[4]
    c,r,s=sub(sub(D,T),scale(W0,t))[:3]
    u=V0[0]-theta[20]  # the free coefficient of Q12 adds a constant to C8
    rec,C8,out=rows(Y,*high,t,u,c,s,r)
    assert D==rec and out==[0]*11
    assert C8[0]==theta[20] and (alpha*f-2*s,alpha*g-2*r)==(-2,3)
    _,_,restricted=rows(Y,*high,t,u,c,alpha*f/2,alpha*g/2)
    assert any(restricted)
    print('Regular raw witness: det mod 101 = 99, h = -5, free coefficients = -2,3.')
    print('Full eleven rows vanish. Restricted S6,S5:',restricted[1:3])


def raw_regression():
    # Do not use an inverse or any guard. Read alpha from the two Q8 weights
    # of the two degree-twelve operands and the octic constant from the Q12 shift.
    from random import Random
    src=run_path(str(Path(__file__).parent/'inputs'/'five-d'/'verify.py'))
    rng=Random(310512)
    zero_alpha=zero_h=0
    for batch in range(48):
        theta=[0]+[rng.randint(-2,2) for _ in range(31)]+[1]
        if batch%4==0:
            theta[12]=theta[24]
        if batch%6==0:
            theta[2]=theta[3]=theta[7]=0
        Y,D=src['circuit'](theta,True)
        Y,D=[list(map(F,pp)) for pp in (Y,D)]
        V=div(Y,mul(D,D))[0]
        W,L=div(D,V)
        alpha=F(theta[12]-theta[24])
        high=(D[10],D[9],D[8],L[6],L[5],alpha)
        T,V0,W0,_,_,h=section(Y,*high)
        t=D[4]
        c,r,s=sub(sub(D,T),scale(W0,t))[:3]
        rec,C8,out=rows(Y,*high,t,V0[0]-theta[20],c,s,r)
        assert rec==D and out==[0]*11
        zero_alpha+=int(not alpha)
        zero_h+=int(not h)
    assert zero_h and zero_alpha
    print('48 direct gate regressions passed, including alpha=0:',zero_alpha,'and h=0:',zero_h)


def universal():
    ctx=fmpq_mpoly_ctx.get(('a','b','d','f','g','al','t','u','c','s','r')+
                           tuple('y'+str(i) for i in range(19,31)))
    a,b,d,f,g,al,t,u,c,s,r,*ys=ctx.gens()
    Y=[ctx.constant(0)]*19+ys+[ctx.constant(0),ctx.constant(1)]
    D,C8,out=rows(Y,a,b,d,f,g,al,t,u,c,s,r)
    A,B=C8[6],C8[5]
    k,l=a-A,b-B
    assert [pp.derivative(9) for pp in out[:4]]==[0,-al,0,-al*(B-l)]
    assert [pp.derivative(10) for pp in out[:4]]==[0,0,-al,-al*(A-k)]
    assert [pp.derivative(7) for pp in out[:3]]==[0,f,g]
    assert all(pp.derivative(8)==pp.derivative(6)==0 for pp in out[:4])
    assert out[5].derivative(8)==2*s
    assert (out[6]-A*out[4]).derivative(8)==2*r
    print('Symbolic double division with independent s,r and Y19..Y30 passed.')


if __name__=='__main__':
    witness()
    raw_regression()
    universal()
