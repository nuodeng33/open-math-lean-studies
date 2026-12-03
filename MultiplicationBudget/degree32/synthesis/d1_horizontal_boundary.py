"""Check the length-one and two length-two points at horizontal toric infinity."""
from d1_horizontal_upper import universal_rows
from itertools import permutations,combinations
from math import prod
from flint import nmod_mpoly_ctx
from random import Random


RAYS=(((0,0,-1,-3,-2),(1,0,0,0,0),(0,1,0,0,0),(0,0,0,1,0),(0,0,0,0,1)),
      ((-1,-1,-2,-5,-3),(0,0,0,0,1),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0)))
P=1009

def toric(C,f,ray):
    data={}
    for k,c in f.to_dict().items():
        ex=tuple(sum(x*y for x,y in zip(r,k[:5])) for r in ray)
        data[ex+tuple(k[5:])]=c
    mins=tuple(min(k[j] for k in data) for j in range(5))
    return C.from_dict({tuple(x-min(y,0) for x,y in zip(k[:5],mins))+k[5:]:c for k,c in data.items()})

def mod(f,values,ctx):
    terms={}
    for k,c in f.to_dict().items():
        a=int(c.numerator)*pow(int(c.denominator),-1,P)%P
        a*=prod(pow(x,int(i),P) for x,i in zip(values,k[5:]))
        key=k[:5]
        terms[key]=(terms.get(key,0)+a)%P
    return ctx.from_dict(terms)

def value(f,x):
    return sum(int(a)*prod(pow(v,int(j),P) for v,j in zip(x,k)) for k,a in f.to_dict().items())%P

def solve(M,b):
    a=[row[:]+[y] for row,y in zip(M,b)]
    for i in range(len(b)):
        k=next(k for k in range(i,len(b)) if a[k][i])
        a[k],a[i]=a[i],a[k]
        a[i]=[v*pow(a[i][i],-1,P)%P for v in a[i]]
        for j in range(len(b)):
            if i!=j:a[j]=[(s-a[j][i]*t)%P for s,t in zip(a[j],a[i])]
    return [row[-1] for row in a]

def main(slope=0):
    C,native=universal_rows(slope=slope)
    V=list(C.gens());u,v,s,t,g,A,B,k,l=V[:9]
    a,b=A-2*k,B-2*l
    ctx=nmod_mpoly_ctx.get(('d','e','x','y','z'),P)
    rng=Random(34);params=[rng.randrange(1,P) for _ in V[5:]]
    points=[[(0,943,632,869,925)],[(0,0,21,5,704),(0,0,21,695,477)]]
    for chart,ray in enumerate(RAYS):
        rows=[toric(C,f,ray) for f in native]
        if chart==0:
            # s^-1=0, horizontal u,v are proportional to T^-1;
            # the degree-three and degree-two shifts determine G=3T/5.
            gsub=V[:];gsub[4]=3*t/5
            last=None
            for i,f in enumerate(rows):
                d=f.subs({0:0}).compose(*gsub).to_dict()
                minpow=min((e[3]-e[1]-e[2] for e in d),default=0)
                buckets={}
                for e,c in d.items():
                    j=e[3]-e[1]-e[2]-minpow
                    coeff=C.from_dict({(0,)*5+e[5:]:c})
                    term=coeff*(-5*a/8)**e[1]*(-5*b/8)**e[2]
                    buckets[j]=buckets.get(j,C.constant(0))+term
                nonzero={j:f for j,f in buckets.items() if f}
                if i<4:assert not nonzero
                else:
                    powers=sorted(nonzero)
                    assert len(powers)==2 and powers[1]==powers[0]+1
                    last=nonzero
            assert last
        else:
            # d=e=0, v=b/a and T= -5 a S^3/8 enforce the first two rows.
            def centre(f):
                d=f.subs({0:0,1:0})
                if not d:return d,0
                z=V[:];z[4]=-5*a*t**3/8
                out=C.constant(0);raw=d.compose(*z).to_dict();m=max((i[2] for i in raw),default=0)
                by={}
                for i,c in raw.items():
                    aa=list(i);aa[2]=0;by.setdefault(i[2],{})[tuple(aa)]=c
                for j,dd in by.items():out+=C.from_dict(dd)*a**(m-j)*b**j
                return out,m
            face=[centre(f)[0] for f in rows]
            assert face[0]==face[1]==0
            roots=next(f for f,e in face[2].factor()[1] if f.degrees()[3])
            assert roots.degrees()[3]==2
            for f in face[2:]:
                quotient,remainder=divmod(f,roots)
                assert not remainder and quotient.degrees()[3]==0
            # A tangent vector with d-component 1 and e,v-components 0
            # always exists: rows 0,1 have proportional (d,T) columns;
            # rows 2,3,4 have proportional (d,S) columns.
            for i,j,column in [(0,1,4),(2,3,3),(2,4,3)]:
                parts=[centre(f) for f in (rows[i].derivative(0),rows[j].derivative(column),
                                           rows[j].derivative(0),rows[i].derivative(column))]
                (c1,n1),(c2,n2),(c3,n3),(c4,n4)=parts
                n=max(n1+n2,n3+n4)
                assert c1*c2*a**(n-n1-n2)==c3*c4*a**(n-n3-n4)
        # Each face branch has the asserted full transverse order. For the
        # quadratic face there are two distinct simple face points at this
        # specialization; a product over them certifies generic nonvanishing.
        R=[mod(f,params,ctx) for f in rows]
        for x in points[chart]:
            assert not any(value(f,x) for f in R)
            J=[[value(f.derivative(j),x) for j in range(5)] for f in R]
            if chart==0:
                solve(J,[1]*5)
                continue
            good=(0,1,2,4)
            mat=[[J[i][j] for j in range(1,5)] for i in good]
            z=[1]+solve(mat,[-J[i][0]%P for i in good])
            assert z[1:3]==[0,0]
            assert not any(sum(x*y for x,y in zip(row,z))%P for row in J)
            h=[sum(z[i]*z[j]*value(f.derivative(i).derivative(j),x) for i in range(5) for j in range(5))*pow(2,-1,P)%P for f in R]
            zz=solve(mat,[-h[i]%P for i in good])
            transverse=(h[3]+sum(J[3][i+1]*zz[i] for i in range(4)))%P
            assert transverse in ((30,92) if slope==0 else (195,932))
    print("One transverse ray point; two transverse-quadratic cone points. Excess length 5.")

if __name__=="__main__":main()
