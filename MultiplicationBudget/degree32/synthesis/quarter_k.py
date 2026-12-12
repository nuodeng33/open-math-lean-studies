"""Associated forms on the weight-two endpoint of the balanced compactification."""
from flint import fmpq_mpoly_ctx
from quarter_jet import add,mul,scale,div,mix

names='c p r q k t x y l j a b d e u v w z i o g h A B C D L T b5 b6 u5 u6 v5 v6 b4 b7 b8'
ctx=fmpq_mpoly_ctx.get(tuple(names.split()))
c,p,r,q,k,t,x,y,l,j,a,b,d,e,u,v,w,z,i,o,g,h,A,B,C,D,L0,T0,b5,b6,u5,u6,v5,v6,b4,b7,b8=ctx.gens()
one=ctx.constant(1);zero=ctx.constant(0)
def neg(L):return scale(L,-1)
def sub(a,b):return add(a,neg(b))
def system():
    Y0=[0,0,b6*q**6,b5*q**5,e*q**4,d*q**3,b*q**2,a*q,one]
    Y1=[0,u6*q**6,u5*q**5,z*q**4,w*q**3,v*q**2,u*q,zero]
    Y2=[0,v6*q**6,v5*q**5,h*q**4,g*q**3,o*q**2,i*q,zero]
    Y3=[b8*q**6,b7*q**5,b4*q**4,D*q**3,C*q**2,B*q,A]
    cc=[k,c,one];dd=[t,r,p,one]
    Q,R=div(Y0,dd)
    be=R[2];al=Q[4]-c-p
    U,V=div(sub(Q,mul(cc,add(dd,scale(cc,al)))),cc)
    P=add(dd,scale(cc,2*al),U)
    def col(y0,m,n,f):
        X=-2*m
        L=[f,n,m]
        qi,R0=div(sub(y0,mul(Q,L)),dd)
        E=add(qi,neg(mul(cc,L)),scale([0]+P,-X))
        J=E[3];E=sub(E,scale(P,J))
        S=E[2];F=E[1]-S*c
        return [-R0[1]+be*X,-R0[2],F],[J,X],L,S,qi
    ca=col([zero]*8,zero,one,zero)[0]
    cb=col([zero]*8,zero,zero,one)[0]
    E=ca[2]
    def recover(yi,si,m):
        T=col(scale(yi,si),m,zero,zero)[0]
        F=E*(L0 if si is x else T0)
        N=-T[2]-cb[2]*(L0 if si is x else T0)
        Vv=col(scale(yi,E*si),E*m,N,F)
        assert not Vv[0][2]
        return Vv
    M1,C1,D1,U1,Q1=recover(Y1,x,l)
    M2,C2,D2,U2,Q2=recover(Y2,y,j)
    def mixed(H,W):
        D3,Q3=mix(cc,dd,al,P,C1,D1,U1,C2,D2,U2,H,W)
        return add(mul(dd,Q3),mul(D3,Q),mul(D1,Q2),mul(D2,Q1),[be*H],scale(Y3,-x*y*E**2))
    H=-mixed(zero,zero)[6]/3
    W=-mixed(H,zero)[5]/2
    T=mixed(H,W)
    assert not T[6] and not T[5]
    return E,M1,M2,T[:5]
def part(Y,weights,lo,hi=None):
    if hi is None:hi=lo
    return ctx.from_dict({m:a0 for m,a0 in Y.terms() if lo<=sum(x*y for x,y in zip(weights,m))<=hi})

wt=[1,1,2,1,0,3]+[0]*20+[2,2]

def check():
    E,I,J,S=system()
    F=A*x*y+120*l*j
    G=A*a*x*y-B*x*y+30*a*l*j+2*i*l*y+2*j*u*x
    subs=list(ctx.gens())
    subs[4]=one
    subs[26]+=3*l*r
    subs[27]+=3*j*r
    W=[ff.compose(*subs) for ff in [I[0],J[0],I[1],J[1],S[0]-t*S[3],S[1]-r*S[3],S[2]-p*S[3],S[4],S[3]]]
    levels=[6,6,5,5,6,5,4,2,1]
    for Z,level in zip(W,levels):
        assert not part(Z,wt,0,level-1)
    V=[part(Z,wt,m) for Z,m in zip(W,levels)]
    assert V[-1]*2==9*(F*c-G*q)
    assert V[7].derivative(1)==-3*F*(c+2*p-a*q)
    for idx,slot,expected in [(0,31,3*x*q**6),(1,33,3*y*q**6),(2,30,3*x*q**5),
            (3,32,3*y*q**5),(4,36,-9*x*y*q**6),(5,35,-9*x*y*q**5),
            (6,34,-9*x*y*q**4),(7,24,-9*x*y*q**2)]:
        assert V[idx].derivative(slot)==expected
        assert all(not V[ii].derivative(slot) for ii in range(8) if ii!=idx)
    print("Weights and eight independent target pivots verified.")
    special={0:0,1:0,3:0}
    assert W[7].subs(special)==W[8].subs(special)==0
    assert all(not W[7].derivative(ix).subs(special) for ix in (0,1,3))
    assert [v0.subs(special) for v0 in W[:7]]==[
        -3*r**2*(3*L0+8*l*r), -3*r**2*(3*T0+8*j*r),
        6*L0*t, 6*T0*t,
        -3*r*((A*x*y-24*j*l)*r**2-12*L0*T0-27*r*(L0*j+T0*l)),
        36*t*(L0*j+T0*l), -18*L0*T0]
    other=[3,3,2,3,0,3]+[0]*20+[2,2]
    assert part(W[6],other,0,6)==-18*L0*T0-3*t*F*(c+2*p-a*q)
    assert part(W[7],other,0,6)==V[7]
    other[26:]=[6,6]
    for ii in (2,3):
        assert not part(W[ii],other,0,8)
        assert part(W[ii],other,9).derivative(26+ii-2)==6*t
    Y=W[5]-6*j*W[2]-6*l*W[3]-r**2*W[8]-c*W[6]
    assert not part(Y,other,0,8)
    assert part(Y,other,9)==-9*t*(c+2*p-a*q)*(G*q-F*c)/2
    print("Translation by 3*r and the ninth-weight mixed cancellation verified.")


if __name__=='__main__':
    check()
