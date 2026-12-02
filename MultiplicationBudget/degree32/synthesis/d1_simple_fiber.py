"""Four simple points in the original D1 boundary map over F_11."""
from fractions import Fraction as Q
from bc_common import add,coef,mul,scale,src
from tail_signs import data
from d1_chart import primitives,direction

P=11
Y=[1,0,2,9,1,4,1,7,7,7,10,6,3,1,7,0,6,3]+[0]*15
POINTS=[(5,9,3,10,9,3),(6,1,10,9,10,3),(7,2,0,0,3,2),(7,8,2,4,5,1)]


def red(c,p=P):
    c=Q(c)
    return c.numerator*pow(c.denominator,-1,p)%p


def boundary(t):
    c,m,u=data(t)
    s4,s2,s1,s0,d,bb,r4,r2,r1,r0=t[21:]
    head=mul(c,add(mul(m,m),scale(-1,mul(u,u))))
    tail=add(mul([s0,s1,s2,0,s4],add(m,u)),scale(d,mul(c,u)),
             scale(bb,c),[r0,r1,r2,0,r4])
    return [coef(head if i>=17 or i==15 else tail,i) for i in range(31)]


def recover(v):
    x,s,c2,c1,t,g=map(Q,v)
    c,d,g2,g1,theta,w,q,high=primitives(list(map(Q,Y)),x,s,c2,c1,t)
    low,k,r7,V=direction(c,d,g2,g1,g,theta,q)
    assert not any(map(red,high+low+[r7,k[3]]+k[5:]))
    G=[g,g1,g2,0,1]
    C=add(c,scale(2*q,G))
    mu=V[0]-2*q*g
    U=scale(q,add(c,V,[-mu]))
    D=add(d,[-mu*q])
    M=add(D,scale(-1,U))
    E=add(mul(G,D),scale(-1/q,mul(C,U)),scale(-mu,C),src.mono(10,-theta))
    assert red(theta) and red(q) and all(not red(a) or j in (0,1,2,4) for j,a in enumerate(E))
    u0=add(U,scale(-q,C))
    assert all(not red(a) or j in (1,2,4) for j,a in enumerate(u0))
    p=[coef(C,i) for i in (6,5,4,3,2,1,0)]
    p+=[coef(M,i) for i in (10,9,8,6,5,4,3,2,1,0)]
    p+=[q]+[coef(u0,i) for i in (4,2,1)]
    p+=[coef(G,i)/theta for i in (4,2,1,0)]+[-1/(q*theta),-mu/theta]
    p+=[-coef(E,i)/theta for i in (4,2,1,0)]
    assert len(p)==31 and not any(map(red,add(data(p)[1],scale(-1,M))))
    return [red(a) for a in p]


def main():
    target=[Y[32-i] if i>=17 or i==15 else int(i==10) for i in range(31)]
    recovered=[recover(v) for v in POINTS]
    assert len(set(map(tuple,recovered)))==len(POINTS)
    dets=[]
    for p in recovered:
        y=boundary(p)
        assert [a%P for a in y]==target
        cols=[]
        for j in range(31):
            v=p[:]
            v[j]+=P
            diff=[b-a for a,b in zip(y,boundary(v))]
            assert all(a%P==0 for a in diff)
            cols.append([a//P%P for a in diff])
        det=src.det_mod(cols,P)[0]
        assert det
        dets.append(det)
    print("Four distinct simple F11 points on the original 31-coordinate D1 model:",dets)


if __name__=="__main__":
    main()
