"""A genuine fixed C-chart prefix and one transverse degree-sixteen section."""
from flint import fmpz_mat, fmpz_poly, nmod_mpoly_ctx


def prefix():
    x=fmpz_poly([0,1])
    c=x**8+6*x**6+4*x**5+10*x**3
    t=c*x**4
    d=c+x**2
    v=[x,x**2,x**4,c,t]
    w=[x**0]+v
    readout=w+[d*f for f in w]

    def rank(vectors):
        return fmpz_mat([[int(f[i]) for i in range(33)] for f in vectors]).rank()

    # Before centering by subtracting a quartic, the original eighth gate
    # has a=5/2,b=4,c=0. Work with integer multiples to test it.
    assert (2*x**4+7*x**2+8*x)*(2*x**4+5*x**2)==4*c+35*x**4
    assert t==v[2]*v[3]
    squares=[d*v[i]*v[j] for i in range(5) for j in range(i,5)]
    assert rank(readout)==11
    assert rank(readout+squares)==22
    assert rank(readout+[d*x*x,d*x**2*x**2,
               d*(x**8+4*x*x**4+6*x**2*x**4+10*x*x**2),d*c*x**4])==11


def transverse_plane():
    R=nmod_mpoly_ctx.get(('p','q'),1009)
    p,q=R.gens()
    triples=[(196,622,573),(963,531,964),(571,842,119),(543,550,320),
             (569,460,974),(157,591,480),(93,961,108),(435,534,144),
             (989,343,98),(47,151,284)]
    m_and_v=[i*p+j*q+k for i,j,k in triples]
    x,y,z,w=m_and_v[:4]
    vector=[w*w,w*x,w*y,x*z-2*z*z,y*z-3*z*z,x*y-5*z*z]
    a,b,c,e,f,d=[v-v0 for v,v0 in zip(vector,m_and_v[4:])]
    ell=b*c-a*d
    num=5*a*e+2*ell
    num2=5*a*f+3*ell
    P=c*num-b*num2
    Q=num**2-5*b**2*ell
    assert (P.total_degree(),Q.total_degree())==(5,7)

    def leading_in_q(g):
        return R.from_dict({(i,0):v for (i,j),v in g.to_dict().items()
                            if j==g.degrees()[1]})

    assert leading_in_q(P)==R.constant(185) and leading_in_q(Q)==R.constant(963)
    resultant=P.resultant(Q,1)
    bad=P.resultant(a*b,1).gcd(Q.resultant(a*b,1))
    assert resultant.degrees()==(34,0)
    while not (factor:=resultant.gcd(bad)).is_constant():
        resultant=resultant//factor
    assert resultant.degrees()==(16,0)
    assert resultant.gcd(resultant.derivative(0)).is_constant()
    assert sorted((f.degrees()[0],m) for f,m in resultant.factor()[1])==[(2,1),(14,1)]
    coefficients=[696,511,741,875,947,307,7,456,777,147,9,785,905,907,34,573,70]
    target=sum((R.constant(v)*p**i for i,v in enumerate(coefficients)),R.constant(0))
    assert resultant==target
    print('The fixed legal prefix has 11 readouts and 11 independent coefficient directions.')
    print('The certified monic-plane chart has 16 simple geometric points at 1009 (2+14).')


if __name__=='__main__':
    prefix()
    transverse_plane()
