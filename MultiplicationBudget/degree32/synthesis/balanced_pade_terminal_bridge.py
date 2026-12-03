"""Check how the cubic tail equations follow from monic Euclidean division.

The sign convention suppresses the common odd-coordinate factor: multiplication
of two odd slots contributes b. All coefficients other than the displayed
leading slots, and the numerator of degree <=16 with its 15th slot missing,
are independently variable over Q.
"""
from flint import fmpq_mpoly_ctx


def check_low_bridge():
    names = ("b", "s", "c2", "c1", "t", "a", "y", "z", "e")
    mean_slots = tuple(range(9))
    numerator_slots = tuple(range(15)) + (16,)
    names += tuple(f"m{i}" for i in mean_slots) + tuple(f"f{i}" for i in numerator_slots)
    ring = fmpq_mpoly_ctx.get(names)
    terms = dict(zip(names, ring.gens()))
    b,s,c2,c1,t,a,y,z,e = (terms[key] for key in names[:9])
    zero,one = ring.constant(0),ring.constant(1)
    half = one/2
    octic = [t,c1,c2,5*half,s,one,one,zero,one]
    mean = [terms[f"m{i}"] for i in mean_slots] + [-half,-half,zero,one]
    numerator = [terms.get(f"f{i}",zero) for i in range(17)]
    shift = [e,z-3*a/2,y-3*a/2,zero,a]

    def add(f,g):
        return [(f[i] if i<len(f) else zero)+(g[i] if i<len(g) else zero)
                for i in range(max(len(f),len(g)))]
    def mul(f,g):
        out = [zero]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y1 in enumerate(g):
                out[i+j] += x*y1*(b if i%2 and j%2 else one)
        return out
    def div(f,g):
        rem = list(f)
        n = len(g)-1
        assert n%2==0 and g[-1]==one
        quo = [zero]*(len(f)-n)
        for i in reversed(range(len(quo))):
            c = rem.pop()
            quo[i] = c
            for j in range(n):
                rem[i+j] -= c*g[j]*(b if i%2 and j%2 else one)
        return quo,rem

    source = add(numerator,mul(octic,mul(shift,shift)))
    S,R = div(source,add(mean,shift))
    sigma,_ = div(numerator,mean)
    j,p,q = a*a,a*y,a*z
    assert S[4]==sigma[4]+j and S[3]==zero
    assert S[2]==sigma[2]-3*j/2+2*p
    assert S[1]==sigma[1]-3*j/2+2*q
    signed = [a*S[2]+(y-5*a/2)*S[4],
              a*S[1]+(z-5*a/2)*S[4],
              (z-3*a/2)*S[2]+(y-3*a/2)*S[1]-5*a*S[4]/2]
    columns = {}
    for i in (0,1,2,4):
        basis = [zero]*i + [one]
        columns[i] = div(mul(basis,mean),octic)[1]
    J = div(numerator,octic)[1]
    true_remainder = div(R,octic)[1]
    for i,oddpart in zip((6,5,3),signed):
        observed = sum((S[k]*columns[k][i] for k in columns),zero) - J[i]+oddpart
        assert observed == -true_remainder[i]
    print("Signed cubic rows agree identically with the true Euclidean remainder over Q.")


if __name__=="__main__":
    check_low_bridge()
