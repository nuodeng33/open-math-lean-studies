"""Pure sextic amplitude and its first odd correction at the ratio-two face."""
from flint import fmpq_mpoly_ctx

def residues(sextic):
    R = fmpq_mpoly_ctx.get(('r','odd','U','V','T'))
    r,b,U,V,T = R.gens()
    one,zero = R.constant(1),R.constant(0)
    def reduce(f):
        return R.from_dict({i:c for i,c in f.to_dict().items() if i[0]<=3 and i[1]<=1})
    def get(f,i):
        return f[i] if 0<=i<len(f) else zero
    def division(f,g,n,square=False):
        v=[one]
        for j in range(1,n+1):
            d=v if square else g
            h= get(f,j)-sum((get(d,i)*v[j-i] for i in range(1,j+1)),zero)
            v.append(reduce(h/2 if square else h))
        return v
    def mul(f,g):
        return [reduce(sum((get(f,j)*get(g,i-j) for j in range(i+1)),zero))
                for i in range(len(f)+len(g)-1)]
    if not sextic:
        b=zero
    l=b/2
    C=[one,zero,zero,b,zero,zero,-2*r/3,zero,zero]
    if not sextic:
        C[6],C[7]=zero,-2*r/3
    Y=[one,zero,zero,3*b+2*l]+[zero]*29
    W=division(division(Y,C,15),[],15,True)
    H=division(mul(C,C),W,7)
    D=[get(W,i)+get(C,i-4)+get(H,i-8)/2 for i in range(13)]
    D[8]+=U;D[11]+=U*l;D[12]+=V+3*U
    D[10]+=-W[14]-H[6]/2
    D[11]+=-W[15]-H[7]/2
    D[10 if sextic else 11]+=T*r/2
    f=Y[::-1]
    for i in range(20,-1,-1):
        for j in range(1,13):
            f[i+12-j] = reduce(f[i+12-j]-f[i+12]*D[j])
    f[5]-=b*f[8]
    f[3]-=b*f[6]/2
    f[7]-=b*f[10]
    def coefficient(f,k):
        return R.from_dict({(0,0,*e[2:]):v for e,v in f.to_dict().items() if e[:2]==(k,int(sextic))})
    powers = (3,2,4,2,3,3) if sextic else (3,4,2,4,3,3)
    return [coefficient(f[k],power) for k,power in zip((11,9,6,5,3,7),powers)]


def main():
    import sympy as S
    from superquartic_balanced import rows
    U,V,T,K,L,c = S.symbols("U V T K L c")
    angles=rows(False)
    sextic=residues(True)
    quintic=residues(False)
    assert all(sextic[i]*(-2)==quintic[j] for i,j in ((0,0),(3,2),(4,4),(5,5)))
    for label,head,other,correction in (("sextic",K,L,sextic),("quintic",L,K,quintic)):
        def expression(poly):
            return sum(S.Rational(int(x.numerator),int(x.denominator))*U**idx[2]*V**idx[3]*T**idx[4]
                       for idx,x in poly.to_dict().items())
        fs=[a.subs(head,0)+c*expression(b) for a,b in zip(angles[:5],correction[:5])]
        assert S.expand(fs[0]).coeff(V)==-S.Rational(4,3)
        assert S.expand(fs[0]).coeff(T,2)==S.Rational(1,2)
        assert S.expand(fs[1]).coeff(T).coeff(V)==1
        for e,variable in (("zero theta",T),("zero prefix",other)):
            vs=(U,V,other,c) if variable==T else (U,V,T,c)
            basis=S.groebner([z.subs(variable,0) for z in fs],*vs,order="grevlex",domain=S.QQ)
            assert [a.as_expr() for a in basis.polys]==[1]
            print(label,e,": [1]")

if __name__=="__main__":
    main()
