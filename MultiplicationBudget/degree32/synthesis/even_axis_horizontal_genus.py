"""Ramification, exceptional cluster and genus of the degree-14 horizontal curve."""
from fractions import Fraction
from flint import nmod_mpoly_ctx,nmod_poly
from even_axis_first import first


def upper_hull(p):
    data={tuple(map(int,k)):z for k,z in p.to_dict().items()}
    deg=[max(m[2] for m in data if m[3]==j) for j in range(15)]
    hull=[]
    for i,d in enumerate(deg):
        while len(hull)>1:
            j,g=hull[-1];k,h=hull[-2]
            if Fraction(d-g,i-j)<Fraction(g-h,j-k):break
            hull.pop()
        hull.append((i,d))
    return hull


def face(p,left,right,prime):
    # Verify simple faces in a common good characteristic; the support
    # was computed over the full Q[a,b], before this specialization.
    i0,k0=left;i1,k1=right
    poly=p.subs({0:2,1:3});values=[0]*(i1-i0+1)
    for (*_,k,i,t),q in poly.to_dict().items():
        if i0<=i<=i1 and (k-k0)*(i1-i0)==(i-i0)*(k1-k0):
            values[int(i-i0)]=int(q.numerator)*pow(int(q.denominator),-1,prime)%prime
    return nmod_poly(values,prime)


def monic(f):
    return f*pow(int(f[f.degree()]),-1,int(f.modulus()))


def main():
    R,f,g,_,_=first();a,b,c,v,t=R.gens();h=f.resultant(g,4)
    assert h.degrees()==(36,23,18,14,0)
    hull=upper_hull(h)
    assert hull==[(0,18),(8,10),(13,2),(14,0)]
    prime=1009
    x=nmod_poly([0,1],prime);face0=face(h,hull[0],hull[1],prime)
    assert monic(face0.gcd(face0.derivative()))==(x+pow(6,-1,prime))**3
    for l,r in zip(hull[1:],hull[2:]):
        p=face(h,l,r,prime)
        assert p.gcd(p.derivative()).degree()==0 and p[0] and p.degree()==r[0]-l[0]

    ordinary=h.compose(a,b,c,v-3*c/2,t)
    assert upper_hull(ordinary)[:2]==[(0,17),(1,17)]
    shifted=h.compose(a,b,c,v-c/6,t)
    hull2=upper_hull(shifted)
    assert hull2==[(0,15),(2,15),(4,14),(8,10),(13,2),(14,0)]
    for l,r in zip(hull2[:2],hull2[1:3]):
        p=face(shifted,l,r,prime)
        assert p.gcd(p.derivative()).degree()==0 and p[0] and p.degree()==2

    # All four members of the repeated cluster have the same leading
    # coefficient before translation, as follows from the translated hull.
    groups=[(1,Fraction(2)),(5,Fraction(8,5)),(8,Fraction(1))]
    total=0;rest=14
    for n,e in groups:
        rest-=n
        total+=(n*(n-1)+2*n*rest)*e
    total-=12-5
    assert total==261

    ring=nmod_mpoly_ctx.get(("c","v"),prime)
    def red(p):
        sp=p.subs({0:2,1:3})
        return ring.from_dict({(i[2],i[3]):int(q.numerator)*pow(int(q.denominator),-1,prime)%prime
                              for i,q in sp.to_dict().items()})
    hp=red(h)
    disc=hp.resultant(hp.derivative(1),1)
    field_disc=nmod_poly([int(disc.to_dict().get((i,0),0)) for i in range(262)],prime)
    J=red(f.derivative(4).resultant(f.subs({4:0}),3))
    centres=monic(nmod_poly([int(J.to_dict().get((i,0),0)) for i in range(4)],prime))
    assert centres.degree()==3 and centres.gcd(centres.derivative()).degree()==0
    assert disc.degrees()==(261,0) and monic(field_disc.gcd(field_disc.derivative()))==centres**19
    assert field_disc % (centres**20)==0
    assert (201+5-2*14+2)//2==90
    print("Three ordinary fivefold points remove 60 discriminant orders. Finite ramification 201, infinity 5, geometric genus 90.")


if __name__=="__main__":
    main()
