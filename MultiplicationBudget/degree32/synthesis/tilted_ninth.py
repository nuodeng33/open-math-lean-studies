"""Native equations when the ninth and tenth outputs have the same pole."""
from flint import fmpq,nmod_mat,nmod_mpoly_ctx
from even_axis_trigonal import rows


def fifth(ring,t,v,c,b,a):
    one=ring.constant(1)
    D=[t,v,c,b,a,-one/2,one]
    rem=[ring.constant(0)]*16+[one]
    for i in reversed(range(11)):
        for j in range(6):
            rem[i+j]-=rem[6+i]*D[j]
    return rem[5],rem[3]-rem[4]


def main():
    ring,f,_=rows()
    v,c,b,a,t=ring.gens()[:5]
    K,F=fifth(ring,t,v,c,b,a)
    assert F==f[0] and K.degrees()[4]==F.degrees()[4]==1
    assert K.derivative(4)==2*v+3*c-6*b*a+3*b-6*a*a+5*a/2-ring.constant(3)/16
    curve=F.resultant(K,4)
    assert len(curve.to_dict())==130 and curve.degrees()[:5]==(3,4,5,7,0)
    assert curve.derivative(1).derivative(1).derivative(1).derivative(1)==ring.constant(36)
    top=ring.from_dict({m:q for m,q in curve.to_dict().items() if m[0]+m[1]==4})
    assert top==c*c*(2*v+3*c)*(6*v+c)/2
    assert curve.derivative(0).derivative(0).derivative(0)/6==6*b-6*a-ring.constant(1)/4
    # This is a direct ten-variable Jacobian, with both constant pivots already eliminated.
    p=11
    z=nmod_mpoly_ctx.get(ring.names(),p)
    def cp(h):
        return z.from_dict({m:int(q.numerator)*pow(int(q.denominator),-1,p)%p for m,q in h.to_dict().items()})
    point=[8,8,9,7,5,7,8,0,4,8,2,0]
    axes=(0,1,2,3,4,5,6,8,9,10)
    polys=list(map(cp,f))
    assert [int(h(*point)) for h in polys]==[0,0,0,2,0,0,0,0,0,0]
    polys[3]=cp(K)
    assert all(int(h(*point))==0 for h in polys)
    J=nmod_mat([[int(h.derivative(j)(*point)) for j in axes] for h in polys],p)
    assert int(J.det())==1 and int(cp(8*a+4*ring.gen(9)-3)(*point))%11!=0
    print("Ninth tilted pencil: a true regular centre modulo 11 with ninth residual 2 and determinant 1.")
    print("The zero-tenth exceptional divisor satisfies the universal monic quartic with leading coefficient 3/2.")


if __name__=="__main__":
    main()
