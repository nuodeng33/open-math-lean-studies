"""The cubic input scale with a dominant quintic coefficient, over Q[gamma,v]."""
from flint import fmpq_mpoly_ctx, fmpq


def main():
    ring = fmpq_mpoly_ctx.get(("gamma","v","X"))
    gamma,v,X = ring.gens()
    one,zero=ring.constant(1),ring.constant(0)
    c={3:one,6:gamma}
    reverse,W,rho=[one],[one],[one]
    for j in range(1,18):
        reverse.append(-sum((z*reverse[j-i] for i,z in c.items() if i<=j),zero))
        W.append((reverse[j]-sum((W[i]*W[j-i] for i in range(1,j)),zero))/2)
        rho.append(W[j]-sum((z*rho[j-i] for i,z in c.items() if i<=j),zero))
    S=X**8+X**5+gamma*X**2
    D=sum((W[i]*X**(12-i) for i in range(13)),zero)
    def div_x(f,g):
        quotient=zero
        while f and f.degrees()[2]>=g.degrees()[2]:
            degree=f.degrees()[2]
            lead=sum((ring.from_dict({(a,b,0):z}) for (a,b,k),z in f.to_dict().items()
                      if k==degree),zero)
            term=lead*X**(degree-g.degrees()[2])
            quotient+=term
            f-=term*g
        return quotient,f
    def row(f,j):
        return sum((ring.from_dict({(a,b,0):z}) for (a,b,k),z in f.to_dict().items() if k==j),zero)
    def pi(f):
        return f-row(f,8)*S
    V,E=div_x(X**32,D**2)
    J,E=div_x(E,D)
    M,L=div_x(D,V)
    assert V==S and J.degrees()[2]<=6
    assert M==X**4-3*X/2 and L.degrees()[2]<=6
    assert W[15]==(-63+280*gamma-240*gamma**2)/256
    assert W[14]==W[17]==0 and rho[7]==0
    assert -(rho[9]-3*rho[6]/2)/2==5*one/2-3*gamma
    assert rho[6]==15*one/8-3*gamma/2 and W[15].subs({0:fmpq(5,6)})==one*11/768
    # When z dominates y, project the cubic and quadratic coefficients of the native shift.
    cubic=pi(-v**3*M**2-3*v**2*M*X-2*v*X**2)
    quadratic=pi(-v*v*M*L-2*v*X*L+X**2*V)
    assert row(cubic,5)==v*v*(4*v-3)
    assert row(quadratic,9)==0
    assert row(quadratic,7)==1-2*v*rho[6]-v*v*(-25*one/8+9*gamma/2)
    assert row(quadratic,10)==1-v*v*rho[6]
    seven=row(quadratic,7).subs({1:fmpq(3,4)})
    assert seven==-(7+36*gamma)/128
    assert row(quadratic,10).subs({1:fmpq(3,4),0:fmpq(-7,36)})==-7*one/32
    assert 280**2-4*240*63==256*70
    print("W[-3] discriminant 256*70. The two shift directions are 0 and 3/4.")
    print("Seventh slot forces gamma=-7/36, and the tenth quadratic coefficient is -7/32.")


if __name__=="__main__":
    main()
