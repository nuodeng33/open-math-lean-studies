"""Small exact identities at the second Newton radius of the quartic centre."""
from functools import reduce
from itertools import combinations
from flint import fmpq, fmpq_poly, fmpq_mpoly_ctx


def division(dividend, sparse, degree):
    a = dividend[:]
    zero = a[0]*0
    q = [zero]*(len(a)-degree)
    for n in range(len(a)-1, degree-1, -1):
        q[n-degree] = a[n]
        for k, y in sparse.items():
            a[n-degree+k] -= a[n]*y
    return q, a[:degree]


def gcd_resultants(rows, axis):
    return reduce(lambda a,b:a.gcd(b),
                  (a.resultant(b,axis) for a,b in combinations(rows,2)))


def check():
    ctx=fmpq_mpoly_ctx.get(('p','r','i','d','v','f','j'))
    p,r,i,d,v,f,j=ctx.gens();zero=ctx.constant(0);one=ctx.constant(1)
    sparse={8:p,6:v,4:r,2:i,1:j,0:d}
    _,base=division([zero]*32+[one],sparse,12)
    assert base[11]==2*j*(i-3*p*v)
    assert base[9]==j*(4*p**3-6*p*r+2*d-3*v*v)
    assert base[7]==2*j*(3*p*p*v-2*p*i-3*r*v)
    when_v=[x.compose(p,-p*p,3*p*v,(3*v*v-10*p**3)/2,v,f,j) for x in base]
    assert when_v[3]==5*v*j*(8*p**3-v*v)
    assert when_v[5]==5*j*p*(2*p**3-3*v*v)
    when_zero=[x.compose(p,r,zero,-2*p**3+3*p*r,zero,f,j) for x in base]
    assert when_zero[6]==-2*p*j*j
    assert when_zero[5].subs({0:0})==-3*j*r*r
    assert when_zero[10].subs({0:0,1:0})==j*j

    # At an even leading divisor, the perturbation is X(f*T²+j).
    sparse={4:p,3:v,2:r,1:i,0:d}
    Q,e=division([zero]*16+[one],sparse,6)
    shifted=[zero]*13
    for k,h in enumerate(Q):
        shifted[k]+=j*h;shifted[k+2]+=f*h
    _,odd=division(shifted,sparse,6)
    assert e[3]==base[6].subs({6:0}) and e[5]==base[10].subs({6:0})

    # f=0 gives the same five equations as the angular odd case.
    for k in range(1,6):
        assert odd[k].subs({5:0})==-base[2*k+1]
    rows=[x.subs({4:0}) for x in odd]
    specific=[x.compose(p,-p*p,i,5*p**3,zero,f,3*p*f) for x in rows]
    assert not any(specific[k] for k in (1,3,5))
    assert e[3].compose(p,-p*p,i,5*p**3,zero,f,j)==-30*i*p**4
    assert specific[2].subs({0:0})==3*i*i*f

    # v and f units. New variables t=i/(3v)-p and g=j/f-3p
    # occupy the old i,j slots; fifth and third odd slots solve r,d.
    t,g=i,j
    def change(x):return x.compose(p,-p*p+g*t,3*v*(p+t),d,v,one,3*p+g)
    assert not change(odd[5]); eq=change(odd[3]);assert eq.derivative(3)==6*v
    dv=-eq.subs({3:0})/(6*v)
    def square_var(h):
        result={}
        for powers,c in h.to_dict().items():
            ind=list(powers);assert ind[4]%2==0;ind[4]//=2;result[tuple(ind)]=c
        return ctx.from_dict(result)
    fields=[]
    for n,x in enumerate((odd[1],odd[2],odd[4],e[3])):
        h=change(x).compose(p,r,t,dv,v,f,g)
        fields.append(square_var(h/v if n in (0,3) else h))
    assert all(h.degrees()[4]<=1 for h in fields)
    for n,h in enumerate(fields):
        # p,t,g have weight one; v now denotes v², of weight three.
        assert len({e[0]+e[2]+e[6]+3*e[4] for e in h.to_dict()})==1
    chart=[h.subs({0:1}) for h in fields]
    slopes=[h.derivative(4) for h in chart];intercepts=[h.subs({4:0}) for h in chart]
    minors=[slopes[a]*intercepts[b]-slopes[b]*intercepts[a] for a,b in combinations(range(4),2)]
    assert gcd_resultants(minors,2)==g*g and gcd_resultants(minors,6)==t*t
    assert reduce(lambda a,b:a.gcd(b),(h.subs({2:0,6:0}) for h in chart)).is_constant()
    for slot,other in ((2,g),(6,t)):
        special=[h.subs({0:0,slot:1}) for h in fields]
        assert gcd_resultants(special,4)==other
        assert reduce(lambda a,b:a.gcd(b),(h.subs({2:0,6:0}) for h in special))==v
    assert dv.subs({0:0,2:0,6:0})==2*v*v/3
    assert e[5].compose(zero,zero,zero,2*v*v/3,v,one,zero)==0

    # Exceptional quartic shapes. G,J are coefficients of z in Q and zQ mod d.
    bb=lambda h:h.subs({2:0,4:0})
    G,J=bb(odd[2]).derivative(6),bb(odd[2]).derivative(5)
    H,L=bb(odd[4]).derivative(6),bb(odd[4]).derivative(5)
    assert G.subs({0:1}).resultant(J.subs({0:1}),3)==-2*(3*r-1)*(3*r*r-2*r+1)
    assert G.subs({0:0})==3*r*r and H.subs({0:0,1:0})==-2*d
    assert L.subs({0:0,1:0})==0
    Qr=fmpq;z=fmpq_poly([0,1]);onez=fmpq_poly([1])
    for cubic,w,goal in ((z**3+1,z,(-6*z,-4*onez)),
                (z**3+z*z+z/3+Qr(1,6),z+1,(4*z*z+z-Qr(5,3),-4*z*z+2))):
        q=z**8//cubic
        def mix(y): return (y*(w*q//cubic)+w*(y*q//cubic))%cubic
        assert (mix(z),mix(onez))==goal
    print('Secondary radius: angular odd gives a square; the even sextic centre is unique.')
    print('At a quartic secondary centre the two exceptional mixed pencils have no common zero.')


if __name__=='__main__':check()
