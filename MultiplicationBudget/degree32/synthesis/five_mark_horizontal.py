"""Exact certificates for the moving fivefold mark and three signed C walls."""
from math import comb
import cofactor_monodromy as p
import c_wall_duals as wall
from root_pencil_curve import evaluate


TEMPLATE = [85,900,769,110,655,21,633,733,937,126,219,283,846,479,
            963,671,75,460,267,453,436,701,540,279,911,233,613,1]


def mark(y, prime):
    d3 = p.deriv(p.deriv(p.deriv(y)))
    c = y[31] * pow(32, -1, prime) % prime
    return p.mod(p.add(d3, p.scale(p.mul([c,1],p.deriv(d3)),-1)),prime)


def residue(f, g, prime):
    return p.remainder(p.mod(f,prime),g,prime)


def field_power(x, n, g, prime):
    v = [1]
    while n:
        if n % 2:
            v = residue(p.mul(v,x),g,prime)
        n //= 2
        if n:
            x = residue(p.mul(x,x),g,prime)
    return v


def factor_type(g, prime):
    """For squarefree g, x^(p^d)-x selects exactly degrees dividing d."""
    assert p.gcd_mod(g,p.mod(p.deriv(g),prime),prime)==[1]
    degrees = []
    f = [0,1]
    for d in range(1,len(g)):
        f = field_power(f,prime,g,prime)
        h = p.gcd_mod(g,p.mod(p.add(f,[0,-1]),prime),prime)
        new = len(h)-1-sum(i for i in degrees if d%i==0)
        assert new>=0 and new%d==0
        degrees += [d]*(new//d)
        if sum(degrees)==len(g)-1:
            return degrees
    raise ArithmeticError("incomplete factor accounting")


def check_horizontal_group():
    prime=1009
    values=[]
    for t,expected in [(1,[1,27]),(5,[1,2,25]),(12,[28])]:
        y=TEMPLATE
        for _ in range(5):
            y=p.mod(p.mul(y,[-t,1]),prime)
        phi=mark(y,prime)
        f,r=p.div_monic(phi,[-t,1])
        assert not p.mod(r,prime)
        f=p.mod(f,prime)
        assert len(f)==29 and factor_type(f,prime)==expected
        values.append(p.resultant(f,p.mod(p.deriv(f),prime),prime))
    assert values==[714,649,420]
    assert pow(values[0]*values[1],(prime-1)//2,prime)==prime-1
    print("residual 28 marks: Frobenius types (1,27), (1,2,25), (28); resultants",values)


def wall_value(j, parameters):
    y=wall.third_wall(parameters) if j==4 else wall.boundary(parameters,j)
    return [wall.red(a) for a in y]


def check_wall(j):
    prime=101
    z=wall.WITNESS[:]
    z[26]=0
    u=mark(wall_value(j,z),prime)
    z[26]=1
    v=p.mod(p.add(mark(wall_value(j,z),prime),p.scale(u,-1)),prime)
    assert (len(u)-1,len(v)-1)==(29,9)
    w=p.mod(p.add(p.mul(p.deriv(u),v),p.scale(p.mul(u,p.deriv(v)),-1)),prime)
    assert len(w)==38
    assert p.gcd_mod(u,v,prime)==p.gcd_mod(v,p.mod(p.deriv(v),prime),prime)==[1]
    assert p.gcd_mod(w,p.mod(p.deriv(w),prime),prime)==[1]
    def resultant_at(k):
        return p.resultant(w,p.mod(p.add(u,p.scale(v,k)),prime),prime)
    xi=p.interpolate([resultant_at(k) for k in range(38)],prime)
    assert len(xi)==38 and p.gcd_mod(xi,p.mod(p.deriv(xi),prime),prime)==[1]
    for k in (38,100):
        assert evaluate(xi,k)%prime==resultant_at(k)
    assert (xi[0],xi[-1])=={1:(5,42),2:(14,47),4:(1,48)}[j]

    # At a genuine mark the Taylor truncation is a free quartic. Recenter
    # the moving root velocity before using the centered wall normal.
    y=wall_value(j,wall.WITNESS)
    ell=wall.normal(j)
    phi=mark(y,prime)
    def normal_at(t):
        P=y[:]
        for k in reversed(range(5)):
            c=sum(comb(a,k)*P[a]*pow(t,a-k,prime) for a in range(k,33))%prime
            for i in range(k+1):
                P[i]=(P[i]-c*comb(k,i)*pow(-t,k-i,prime))%prime
        quotient,_=p.div_monic(P,[-t,1])
        return sum(ell[i]*(quotient[i]-pow(32,-1,prime)*(i+1)*P[i+1])
                   for i in range(31))%prime
    # Each coefficient of the fourth Taylor truncation at degree i is a
    # polynomial in t of degree at most 32-i; division lowers this to 31-i.
    n=p.interpolate([normal_at(t) for t in range(32)],prime)
    assert all(evaluate(n,t)%prime==normal_at(t) for t in (32,87))
    assert p.resultant(phi,n,prime)=={1:53,2:46,4:83}[j]
    print("wall",j,"mark group S29, simple critical values",len(xi)-1,
          "transverse resultant",p.resultant(phi,n,prime))


if __name__=="__main__":
    check_horizontal_group()
    for wall_index in (1,2,4):
        check_wall(wall_index)
