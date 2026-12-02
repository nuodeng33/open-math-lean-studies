"""Rational checks for the characteristic-zero shift cubic and its residue conic."""
from fractions import Fraction as Q

from five_bridge import (add, sub, scale, mul, divide, vector, old,
                         ser_div, ser_sqrt, reversed_coeffs)


def total(*parts):
    result = []
    for part in parts:
        result = add(result, part)
    return result


def shifts():
    # V,M,L,J,E may be chosen independently for the division identity.
    V = list(map(Q, [4, -3, 7, 2, -4, 5, -1, 0, 1]))
    M = list(map(Q, [2, 5, -3, 0, 1]))
    L = list(map(Q, [1, -3, 0, 6, -7, 4, -2]))
    J = list(map(Q, [3, -4, 5, 0, 1, 3, 4, -5, -3, 2, 7, -6]))
    E = list(map(Q, [1, 3, -2, -1, 6, 8, 5, 2, 9, 7, -5, 1]))
    D = add(mul(M, V), L)
    F = total(mul(mul(D,D),V), mul(D,J), E)
    basis = [old.monomial(i) for i in (0, 1, 2, 4)] + [V]
    def project(poly):
        reduced, _ = old.divide_pivots(poly, basis)
        return tuple(reduced[i] for i in (10, 9, 7, 6, 5, 3))
    def row(u, y, z):
        w = [0,z,y]
        P = add(scale(u,M),w)
        quo, rem = divide(mul(P,J),D)
        c = (2*y*z-rem[11]+E[11])/J[11]
        K = add(P,[c])
        direct = divide(F,add(D,K))[1]
        assert direct[11] == 0
        model = total(E,scale(-1,rem),scale(-c,J),scale(-u*u,mul(M,L)),
                      scale(-2*u,mul(w,L)),mul(mul(w,w),V),scale(-y*y,D),
                      scale(-2*u*c,L),scale(2*c,mul(w,V)),mul(K,quo),
                      scale(-u**3,mul(M,M)),scale(-3*u*u,mul(M,w)),
                      scale(-2*u,mul(w,w)))
        assert project(direct) == project(model)
        return project(direct)
    for u,y,z in [(1,2,3),(-2,5,-1),(2,-3,0),(7,0,2),(3,0,0)]:
        data=[row(i*u,i*y,i*z) for i in range(4)]
        leading=[(d-3*c+3*b-a)/6 for a,b,c,d in zip(*data)]
        assert leading[1] == 4*Q(y*z*z,J[11])
        assert leading[2] == 4*Q(y*z,J[11])*(V[5]*y+V[6]*z)
    print("independent shifts match direct division; cubic terms of rows 9 and 7 verified")


def series_barrier():
    A,k,l=Q(1),Q(3),Q(2)
    h=l*(2*k-A)
    def evaluate(s,e,f,y19):
        target=vector(32,{32:1,30:3*A+2*k,29:2*l,28:-3,27:(6*A+2*k)*l,
                          26:7,25:-3,24:11,23:5,22:-2,21:1,20:3,19:y19})
        C=vector(8,{8:1,6:A,4:s,2:e,1:f})
        rc=reversed_coeffs(C,8)
        W=ser_sqrt(ser_div(reversed_coeffs(target,32),rc))
        tau=ser_div(W,rc)
        return tau[7],-(tau[9]+k*tau[7]+l*tau[6])/2,-2*W[13]/h
    def slice(s,y19):
        t5,_,_=evaluate(s,0,0,y19)
        f=2*t5/3
        t5,sig,_=evaluate(s,0,f,y19)
        assert t5==0
        e=-sig/(3*l/2)
        t5,sig,q2=evaluate(s,e,f,y19)
        assert t5==sig==0
        q=(l*s-l*A*A-f)/(4*l)
        return f,e,q,q2,q*q-q2
    for y19 in [Q(0),Q(1),Q(7,3)]:
        data=[slice(Q(s),y19) for s in range(6)]
        for i in range(len(data)-2):
            a,b,c=data[i:i+3]
            assert b[0]-a[0] == -l and b[2]-a[2] == Q(1,2)
            assert c[1]-2*b[1]+a[1]==0
            assert c[3]-2*b[3]+a[3]==Q(3,2)
            assert c[4]-2*b[4]+a[4]==-1
    assert slice(Q(2),Q(1))[-1]-slice(Q(2),Q(0))[-1]==1/h
    print("residual conic: coefficient -1/2; independent Y19 slope", 1/h)


def final_centre():
    M = list(map(Q,[3,0,-2,0,1]))
    N = list(map(Q,[-1,0,1]))
    V = list(map(Q,[2,4,-3,6,-4,5,-1,0,1]))
    B = V[5]
    L = list(map(Q,[-2,3,2,7,-3]))
    J0 = list(map(Q,[4,3,2,-7,5,1,-8,2,3,-1,6,7]))
    E = list(map(Q,[4,5,3,-1,2,8,3,-5,7,0,4,-2]))
    base=add(mul(M,V),L)
    f=total(mul(mul(base,base),V),mul(base,J0),E)
    basis=[old.monomial(i) for i in (0,1,2,4)]+[V]
    def proj(poly):
        return old.divide_pivots(poly,basis)[0]+[0]*12
    def quantities(Y13,Y15):
        target=add(f,vector(15,{13:Y13,15:Y15}))
        quotient,E0=divide(target,base)
        _,J=divide(quotient,base)
        j=J[11]
        assert L[3]==j and M[1]==0
        q_N,rem_N=divide(mul(N,J),base)
        assert q_N==[J[10],j]
        z=rem_N[11]/2
        S=proj(sub(scale(2*z,mul([0,1],mul(N,V))),rem_N))
        q_M,_=divide(mul(M,J),base)
        T=proj(total(scale(-2,mul(N,L)),mul(N,q_M),mul(M,q_N),
                     scale(-4*z,mul([0,1],N))))
        rowMN,rowNV,rowXV = [proj(p) for p in (mul(M,N),mul(N,V),mul([0,1],V))]
        assert T[5]==T[7]==T[9]==rowMN[5]==rowMN[3]==0
        for u,c in [(Q(-2),Q(3)),(Q(3,2),Q(-1,3))]:
            H=total(scale(u,M),[c,z])
            rows=[]
            for y in range(4):
                actual=add(base,add(scale(y,N),H))
                _,rem=divide(target,actual)
                rows.append(proj(rem))
            for i in (11,10,9,7,6,5,3):
                assert all(r[i]-s[i]==S[i]+u*T[i]-3*u*u*rowMN[i]+2*c*rowNV[i]
                           for r,s in zip(rows[1:],rows))
        ell=S[9]
        c=(ell*rowXV[7]-S[7])/(2*B)
        def reduced(u):
            vec=[S[i]+u*T[i]-3*u*u*rowMN[i]+2*c*rowNV[i]-ell*rowXV[i]
                 for i in range(11)]
            return vec[5],vec[3]-B*vec[6]
        assert reduced(0)[0]==reduced(1)[0]==reduced(2)[0]
        assert reduced(2)[1]-2*reduced(1)[1]+reduced(0)[1]==6*B
        return reduced(0)
    a,b=quantities(0,0)
    assert quantities(1,0)==(a,b-1)
    assert quantities(0,1)[0]==a-1
    print("finite-centre rows: Y15 slope -1, quadratic coefficient",3*B,
          "and Y13 slope -1")


if __name__=="__main__":
    shifts()
    series_barrier()
    final_centre()
