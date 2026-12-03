"""First-divisor equations of the elevenfold angular branch in five even coefficients."""
from flint import fmpq_mpoly_ctx


def first():
    R=fmpq_mpoly_ctx.get(("a","b","c","v","t"))
    a,b,c,v,t=R.gens()
    one,zero=R.constant(1),R.constant(0)
    D=[t,v,c,b,a,-one/2,one]
    y=[[one]]
    for i in range(1,17):
        row=[zero]+y[-1]
        if len(row)>6:
            top=row.pop();row=[z-top*k for z,k in zip(row,D)]
        y.append(row)
    def coeff(row,j):return row[j] if j<len(row) else zero
    P=[one]
    for i in range(1,11):
        P.append(-sum((c0*P[i-j] for j,c0 in enumerate(D[::-1]) if 0<j<=i),zero))
    P=P[::-1]
    def rprod(j):
        return [sum((z*coeff(y[i+j],k) for i,z in enumerate(P)),zero) for k in range(6)]
    rc=y[16]; beta=rc[4]
    p0,p1,p2,p3,p4=map(rprod,range(5))
    mat=[]
    for k in (5,4,3,2,1):
        # E coefficient, and the three lower odd coefficients, then the constant.
        const=(p4[k]+p3[k])/2-beta*(one if k==2 else 5*one/2 if k==1 else zero)
        ec=y[14][k]-3*p4[k]/8+p3[k]/8-beta*(one/4 if k==2 else one/8 if k==1 else zero)
        mat.append([ec,-p2[k],-p1[k],-p0[k],const])
    def determinant(matrix):
        a=[r[:] for r in matrix]
        prev=one
        for k in range(len(a)-1):
            assert a[k][k]
            for i in range(k+1,len(a)):
                for j in range(k+1,len(a)):
                    a[i][j]=(a[i][j]*a[k][k]-a[i][k]*a[k][j])//prev
            prev=a[k][k]
        return a[-1][-1]
    f=rc[3]-rc[4]
    g=determinant(mat)
    minor=determinant([r[:4] for r in mat[:4]])
    return R,f,g,minor,mat


def main():
    from flint import nmod_poly
    R,f,g,m,_=first()
    assert f.degrees()==(6,4,3,2,1) and g.degrees()==(22,15,11,9,5)
    assert m.degrees()==(16,11,7,6,4)
    # The full resultant clears all five powers of the leading affine pivot;
    # it specializes without comparing two independently normalized factors.
    hr=f.resultant(g,4)
    assert hr.degrees()==(36,23,18,14,0)
    assert len(hr.to_dict())==20402

    def fibre(a,b,c,p):
        hu=hr.subs({0:a,1:b,2:c})
        data={k[3]:int(v.numerator)*pow(int(v.denominator),-1,p)%p for k,v in hu.to_dict().items()}
        mod=nmod_poly([data.get(i,0) for i in range(15)],p)
        assert mod.degree()==14 and mod.gcd(mod.derivative()).degree()==0
        return mod
    for a,b,c,p,typ in [(2,3,-1,107,[14]),(2,3,-1,37,[1,13]),(2,3,-1,43,[2,5,7]),
                         (2,3,0,29,[6,8]),(2,3,1,29,[14])]:
        mod=fibre(a,b,c,p)
        assert sorted(v.degree() for v,e in mod.factor()[1])==typ
    from even_axis_divisor import reduce_four
    ph=fibre(0,2,3,29)
    for v,expected in [(16,[18,6,9]),(23,[11,7,21])]:
        assert ph(v)==0
        rs,_,_,_=reduce_four((0,2,3,v),29)
        assert rs==[0]+expected
    assert (18*7-6*11)%29
    print("Horizontal degree 14, two Frobenius parities at 29. The three last rows all vary on the same fibre.")
    print("Cycle types 14; 1+13; 2+5+7 force S14.")

if __name__=="__main__":
    main()
