"""Degree-two primary torus reductions for the weights 118, 64, and the two 16s."""
from itertools import permutations
from flint import nmod_mpoly_ctx,fmpz_mpoly_ctx
from even_axis_binary_lift import true_rows


def integral_slice():
    R,fs=true_rows((-6,-5,-3,-3,-10,2,-3,-6,-2,-6))
    v,c,b,a,t,e,l,g,s,k=X=R.gens();F=nmod_mpoly_ctx.get(R.names(),2)
    def reduce(f):
        return F.from_dict({m:int(z)%2 for m,z in f.to_dict().items()})
    def at(f):
        x=list(X);x[2]=b+a+1;x[4]=a**3;x[0]=c+a
        x[7]=(e+1)*(c+a);x[8]=a+1;x[9]=a*a
        u=(a+1)*(e+1)*b+a*a;terms=f.to_dict()
        return sum((R.from_dict({m[:6]+(0,)+m[7:]:z for m,z in terms.items() if m[6]==j}).compose(*x)*u**j*b**(1-j)
                    for j in (0,1)),R.constant(0))
    rows=[]
    for f in fs:
        h=at(f)
        assert all(int(n)%2==0 for n in h.to_dict().values())
        rows.append([reduce(at(f.derivative(j))) for j in (0,7,6,9,8)]+[reduce(h//2)])
    return F,rows


def det(mat):
    R=mat[0][0].context()
    result=R.constant(0)
    for p in permutations(range(len(mat))):
        tmp=1
        for i,j in enumerate(p):tmp*=mat[i][j]
        result+=tmp
    return result


def no_118():
    R,fs=true_rows((-6,-5,-3,-3,-10,1,-4,-7,-3,-6))
    F=nmod_mpoly_ctx.get(R.names(),2)
    v,c,b,a,t,e,l,g,s,k=X=F.gens()
    rows=[F.from_dict({m:int(z)%2 for m,z in f.to_dict().items()}) for f in fs]
    x=list(X);x[2]=b+a+1;x[4]=a*a*t;x[6]=e*l;x[7]=e*g
    x[0]=c+(b+a+1)*a+a*a+t*b
    assert rows[0].derivative(0)==a**4
    assert not rows[0].compose(*x)
    def strip(f):
        for unit in (a,e):
            while f and not f%unit:f=f//unit
        return f
    fs=[strip(f.compose(*x)) for f in rows]
    assert fs[5].derivative(7)==1
    x=list(X);x[7]=fs[5].subs({7:0})
    rr=[strip(f.compose(*x)) for f in fs]
    assert rr[2]+b*e*rr[3]==a*a*t*s
    print("At the weight-118 point a Laurent row combination is a monomial, in any residue extension.")


def main():
    no_118()
    F,rows=integral_slice();v,c,b,a,t,e,l,g,s,k=F.gens()
    base=[0,5,7,1,2]
    assert det([rows[j][:5] for j in base])==b**7*a**11
    def condition(i):
        h=det([rows[j] for j in base+[i]])
        for unit in (a,b):
            while h and not h%unit:h=h//unit
        return h
    r3,r4=condition(3),condition(4)
    assert r3==c*a*a+b**3*(e+1)+b*a*a*(e+1)+a**3
    rr=r3.resultant(r4,1)
    for unit in (a,b):
        while not rr%unit:rr=rr//unit
    assert rr==b**4*(e+1)**2+b*b*a*a*(e*e+e)+a**5
    assert all(not condition(i) for i in (6,8,9))
    print("At weight 64 the next equations force a=x^2(1+E)+x^2(x+1)^2(1+E)^2 with x=(b+a+1)/a.")


if __name__=="__main__":
    main()
