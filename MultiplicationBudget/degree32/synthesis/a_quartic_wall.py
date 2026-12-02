"""Verify the conic and degree-four residue on A's exceptional quartic wall."""
from fractions import Fraction as Q
from a_prefix_inverse import monic,add,mul,scale,coef,square,src
from c_wall_duals import reduced,red


def parameters(t):
    a,b=Q(t[0],2),Q(t[1],2)
    x,x2,g=[src.mono(j) for j in (1,2,4)]
    e=add(g,scale(a,x2),scale(b,x))
    c=monic(8,{6:2*a,5:2*b,3:2*a*b+t[24]*t[2]})
    sm=[x,x2,g]
    mid=sm+[c]
    T=mul(add(c,src.linear(t[3:6],sm)),add(g,src.linear(t[6:8],sm[:2])))
    ww=[[1]]+mid+[T]
    F=mul(add(T,src.linear(t[8:12],mid)),add(g,src.linear(t[12:14],sm[:2])))
    M=add(F,src.linear(t[14:20],ww))
    w=src.linear(t[20:24],[x,x2,c,T])
    y=add(square(M),scale(-2,mul(e,w)),scale(-t[24],square(w)),src.mono(3,t[2]),
          src.linear(t[25:],ww))
    return y,M,T,e


def main():
    t=[Q((i*i+3*i+2)%17-8) for i in range(31)]
    t[24]=0
    y,m,T,e=parameters(t)
    rows=[]
    for j in range(31):
        v=t[:]
        v[j]+=101
        yy=parameters(v)[0]
        rows.append([red(Q(coef(yy,i)-coef(y,i))/101) for i in range(31)])
    assert src.det_mod(rows,101)[0]==30
    assert len(reduced(rows[:24]+rows[25:],31)[1])==30
    S=add(m,[-t[23]])
    R=add(y,scale(-1,square(S)))
    assert len(R)<=15
    p,q,z=map(lambda i:coef(S,i),(14,13,11))
    H,I,J=map(lambda i:coef(R,i),(14,13,11))
    a,b=coef(e,2),coef(e,1)
    d,f,g=map(lambda i:coef(T,i),(10,9,7))
    # Canonical T is reduced at powers 8,4,2,1,0. This leaves 10,9,7 unchanged.
    u=Q(1,2*t[23])
    assert f==(J-I*d)/H and (a,b)==(p-d-u*H,q-f-u*I)
    assert z==3*a*f+3*b*d-6*a*b+u*J
    k,l=p-d,q-f
    th10,th9=3*a-d,3*b-f
    D=H*th9-I*th10
    assert D==3*H*q-3*I*p-4*J+8*I*d and D
    r12=coef(R,12)
    # A noncanonical T_8 shifts omega in the fifth gate by T_8 and also
    # shifts the relation between eT and the independent eC readout.
    P10=coef(R,10)-I*f-(r12-H*d)*d
    P9=coef(R,9)-H*g-(r12-H*d)*f
    N=H*P9-I*P10
    kappa=N/D
    omega=(P10-kappa*th10)/H
    assert omega==t[11]+coef(T,8)
    P0=2*J-H*q-I*p
    E=H*coef(S,9)+I*coef(S,10)+(r12-H*p)*g-I*l*f-coef(S,12)*J+k*d*J+P0*P10/H
    got=E+kappa*(-4*g+2*z-P0*(3*p-4*d)/H+(3*P0-2*J)*u)
    assert got==coef(R,7)
    print("A quartic wall: transverse determinant 30 mod 101; conic and seventh row verified")


if __name__=="__main__":
    main()
