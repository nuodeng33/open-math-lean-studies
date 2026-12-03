"""Exact common input for the balanced q=0 terminal projection."""
from flint import fmpq, nmod_poly
from balanced_pade_boundary import divide_units, substitute_numerator
from balanced_pade_high_curve import high_curve, low_rows

PRIME = 8101


def residue(c):
    return int(c.numerator)*pow(int(c.denominator), -1, PRIME) % PRIME


def prefix(ring, head):
    """Seven baseline low rows, octic remainder matrix and quotient, over any field."""
    b,s,u,v,t = head
    zero,one = ring.constant(0),ring.constant(1)
    h,tau = low_rows(ring,head,[zero]*4,one/2,one/3)

    def mul(a,c,i,j):
        return a*c*(b if i%2 and j%2 else one)

    octic=[one]
    for n in range(1,9):
        cross=sum(((2*n+i)*mul(octic[i],tau[n-i],i,n-i) for i in range(1,n)),zero)
        octic.append(-(2*n*tau[n]+cross)/(3*n))
    W=[sum((mul(octic[i],tau[n-i],i,n-i) for i in range(min(n,8)+1)),zero)
       for n in range(18)]
    mean=W[:13][::-1]
    C=octic[::-1]

    def divide(f,g):
        q=[]; rem=f[:]
        for i in reversed(range(len(f)-len(g)+1)):
            top=rem.pop()
            q.append(top)
            for j in range(len(g)-1):
                rem[i+j]-=mul(top,g[j],i,j)
        return q[::-1],rem

    x32=[zero]*32+[one]
    def selected(poly):
        _,rem=divide(poly,C)
        return [rem[i] for i in (7,6,5,3)]
    cols=[selected([zero]*i+[mul(one,x,i,j) for j,x in enumerate(mean)])
          for i in (4,2,1,0)]
    rhs=selected(x32)
    quotient,_=divide(x32,mean)
    base=[quotient[j]-sum((mul(C[i],mean[j-i],i,j-i)
                           for i in range(9) if 0<=j-i<13),zero) for j in range(21)]
    assert cols[3][1]==u and cols[3][2]==v
    d=-h[0]/2
    D=-(tau[9]+tau[7]+tau[6])+5*(u+v)/2
    H=h[3]-h[2]-h[1]+(2*s-2)*d
    return h,cols,rhs,base,d,D,H,[W[i] for i in (13,14,15,17)]


def coefficients_in_b(f):
    ring=f.context()
    return [ring.from_dict({(0,)+e[1:]:c for e,c in f.to_dict().items() if e[0]==i})
            for i in range(f.degrees()[0]+1)]


def linear_b(rows):
    a,b=rows
    if a.degrees()[0]<b.degrees()[0]: a,b=b,a
    while b.degrees()[0]>1:
        rem=a
        while rem and rem.degrees()[0]>=b.degrees()[0]:
            k=rem.degrees()[0]-b.degrees()[0]
            rem=(coefficients_in_b(b)[-1]*rem
                 -coefficients_in_b(rem)[-1]*b.context().gen(0)**k*b)
        coeff=coefficients_in_b(rem)
        content=coeff[0]
        for c in coeff[1:]: content=content.gcd(c)
        a,b=b,rem//content
    c,n=coefficients_in_b(b)
    return -c,n


class Data:
    def __init__(self):
        self.gaps,self.high,self.G=high_curve()
        self.ring=self.G.context()
        b,s,u,v,t=self.ring.gens()
        self.vnum=-3*self.gaps[0].subs({3:0})
        row14=substitute_numerator(self.ring,self.gaps[1],3,self.vnum/3,u/3)
        assert row14.derivative(4)==-u**3/18
        self.tnum=18*row14.subs({4:0})
        self.bnum,self.bden=linear_b(self.high)
        assert self.bden % self.G
        for row in self.high:
            co=coefficients_in_b(row)
            val=sum((v*self.bnum**j*self.bden**(len(co)-1-j) for j,v in enumerate(co)),
                    self.ring.constant(0))
            assert not val%self.G
        self.h,self.cols,self.rhs,self.base,self.d,self.D,self.H,gaps=prefix(self.ring,self.ring.gens())
        assert gaps==self.gaps

    def check_vertical_section(self):
        # If 2s+3=0 in characteristic zero the actual high rows force an
        # irreducible degree-16 polynomial for u. Only u is divided out.
        u=self.ring.gen(2)
        rows=[row.subs({1:fmpq(-3,2)})
              for row in self.high]
        f=divide_units(rows[0].resultant(rows[1],0),[u])
        factors=f.factor()[1]
        assert [(h.degrees(),m) for h,m in factors]==[((0,0,16,0,0),1)]

    def check_local_chart(self):
        # Each exposed face is written in its primitive lattice coordinate.
        points={(e[1],e[2]):residue(c) for e,c in self.G.to_dict().items()}
        assert set(k for k in points if k[1]==16)=={(0,16)}
        from math import gcd
        vertices=[(22,0),(16,6),(4,14),(0,16)]
        for (a,b),(c,d) in zip(vertices,vertices[1:]):
            n=gcd(c-a,d-b)
            di,dj=(c-a)//n,(d-b)//n
            assert all(dj*i-di*j<=dj*a-di*b for i,j in points)
            f=nmod_poly([points.get((a+k*di,b+k*dj),0) for k in range(n+1)],PRIME)
            assert f.degree()==n and f[0]
            assert [(p.degree(),m) for p,m in f.factor()[1]]==[(n,1)]
        g0=nmod_poly([points.get((i,0),0) for i in range(23)],PRIME)
        assert all(p.degree()%2==0 for p,m in g0.factor()[1])
        # b is integral at the only finite zero of the quartic b-leading coefficient.
        s0=-3*pow(2,-1,PRIME)%PRIME
        def special(f):
            co={}
            for e,c in f.to_dict().items():
                co[e[2]]=(co.get(e[2],0)+residue(c)*pow(s0,e[1],PRIME))%PRIME
            return nmod_poly([co.get(i,0) for i in range(max(co)+1)],PRIME)
        assert special(self.G).gcd(special(self.bden)).degree()==0
