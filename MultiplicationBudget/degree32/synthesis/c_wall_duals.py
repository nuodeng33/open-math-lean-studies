"""Conormal reconstruction and separation of the three finite C orientation walls."""
from fractions import Fraction as Q
from tail_signs import add, boundary, coef, data, mul, scale, src

P = 101
WITNESS = [2,-2,3,10,1,-2,1, 1,3,2,-3,2,1,2,4,-3,2,
           2,3,-5,0,4,3,-1,5,2,5,7,6,-2,1]


def red(v):
    v=Q(v)
    return v.numerator*pow(v.denominator,-1,P)%P


def third_wall(t):
    a,b=t[:2]
    tau,z=t[3],t[20]
    coords=t[:]
    coords[3]=Q(a*b,2)+tau*z
    c,m,_=data(coords)
    e=add(src.mono(4),[0,Q(b,2),Q(a,2)])
    w=add(scale(t[17],c),[0,t[19],t[18]])
    v8,v4,v2,v1,v0=t[21:26]
    v=add(scale(v8,c),[v0,v1,v2,0,v4])
    beta,r4,r2,r1,r0=t[26:]
    return add(mul(c,add(mul(m,m),scale(-2,mul(e,w)),scale(-z,mul(w,w)),
                         src.mono(3,tau),v)),scale(beta,m),[r0,r1,r2,0,r4])


def reduced(matrix,ncols):
    a=[[red(v) for v in row] for row in matrix]
    pivots=[]
    for j in range(ncols):
        i=len(pivots)
        k=next((k for k in range(i,len(a)) if a[k][j]),None)
        if k is None:
            continue
        a[i],a[k]=a[k],a[i]
        a[i]=[(v*pow(a[i][j],-1,P))%P for v in a[i]]
        for k in range(len(a)):
            if k!=i:
                a[k]=[(v-a[k][j]*w)%P for v,w in zip(a[k],a[i])]
        pivots.append(j)
    return a,pivots


def normal(j,point=WITNESS):
    ev = third_wall if j==4 else lambda t:boundary(t,j)
    y=ev(point)
    rows=[]
    for i in range(31):
        v=point[:]
        v[i]+=P
        yy=ev(v)
        row=[Q(coef(yy,k)-coef(y,k))/P for k in range(31)]
        rows.append([red(c) for c in row])
    det=src.det_mod(rows,P)[0]
    assert det
    if point==WITNESS:
        assert det=={1:81,2:47,4:10}[j]
    a,pivs=reduced(rows[:20]+rows[21:],31)
    free,=set(range(31))-set(pivs)
    ell=[1 if i==free else -a[pivs.index(i)][free]%P for i in range(31)]
    assert all(sum(v*w for v,w in zip(row,ell))%P==0 for row in rows[:20]+rows[21:])
    return ell


def candidate(ell,j):
    ids=(0,1,2,3,4,4+j) if j in (1,2) else tuple(range(7))
    # Order the six unknowns c1,...,c6 first and the constant c0 last.
    mat=[[ell[k+i] for k in (1,2,3,4,5,6,0)]+[-ell[8+i]] for i in ids]
    a,pivs=reduced(mat,7)
    assert pivs==list(range(len(ids)))
    c=[0]*9
    c[8]=1
    for i,pivot in enumerate(pivs):
        c[(pivot+1)%7]=a[i][-1]
    def val(poly,shift=0):
        return sum(v*ell[shift+k] for k,v in enumerate(poly))%P
    if j==4:
        return (2*c[3]-c[6]*c[5])%P,val(mul(c,c))
    d=[1]+[-a[i][6]%P for i in range(6)]
    pol=[[val(mul(c,c),i),2*val(mul(c,d),i)%P,val(mul(d,d),i)] for i in (0,j)]
    (a0,a1,a2),(b0,b1,b2)=pol
    result=((a0*b2-b0*a2)**2-(a0*b1-b0*a1)*(a1*b2-b1*a2))%P
    return result,(a1*b2-b1*a2)%P


def main():
    for j in (1,2,4):
        ell=normal(j)
        results=[candidate(ell,k) for k in (1,2,4)]
        print("wall",j,"conormal tests for types 1, 2, 4:",results)
        for typ,(v,w) in zip((1,2,4),results):
            if j==typ:
                assert v==0 and (w==0 if typ==4 else w!=0)
            else:
                assert (v!=0 or w!=0) if typ==4 else v!=0


if __name__=="__main__":
    main()
