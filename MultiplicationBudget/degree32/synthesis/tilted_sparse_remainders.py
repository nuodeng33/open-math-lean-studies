"""Zero-tenth tilted angle with a monomial first remainder. Test each root packet once."""
from itertools import combinations
from flint import fmpz, fmpz_poly, nmod_mat, nmod_poly
from even_axis_native import build

PRIME = 20161


def packets(m, size):
    # Exponents are modulo m. Translation rotates all roots and is
    # undone exactly by imposing the sum 1/2.
    for ids in combinations(range(m),size):
        if ids[0]:
            break
        if all(tuple(sorted((v-j)%m for v in ids))>=ids for j in ids[1:]):
            yield ids


def class_has_quarter_pair(ids):
    ids=set(ids)
    for j in ids:
        quartet={(j+4*k)%16 for k in range(4)}
        if quartet<=ids:
            p,q=sorted(ids-quartet)
            if (p-q)%16 in (4,12):
                return True
    return False


def main():
    p=PRIME
    assert fmpz(p).is_prime()
    _,native=build(p)
    y=nmod_poly([0,1],p)
    expected={(14,0):(217,5,212,0,0),(14,1):(143,0,0,143,0),
              (14,2):(73,3,70,0,0),(15,0):(335,2,333,0,0),
              (15,1):(201,1,200,0,0),(16,0):(504,7,494,0,3)}
    for (m,z),wanted in expected.items():
        k=16-m
        root=next(r for r in range(2,p) if pow(r,m,p)==1 and
                  all(pow(r,m//q,p)!=1 for q in (2,3,5,7) if m%q==0))
        cyclotomic=fmpz_poly.cyclotomic(m)
        counts=[0]*5
        for ids in packets(m,6-z):
            counts[0]+=1
            roots=[pow(root,i,p) for i in ids]
            trace=sum(roots)%p
            if not trace:
                assert not fmpz_poly([int(i in ids) for i in range(m)])%cyclotomic
                counts[1]+=1
                continue
            scale=pow(2*trace,-1,p)
            D=y**z
            for r in roots:
                D*=y-scale*r
            P,K=divmod(y**16,D)
            assert K==y**k*pow(scale,m,p)
            tt,v,c,b,a=[int(D[i]) for i in range(5)]
            if m==16:
                # From the differential equation proved in the text.
                if (tt-(6*a-12*b-1)*v)%p:
                    counts[2]+=1
                else:
                    assert class_has_quarter_pair(ids)
                    counts[4]+=1
                continue
            rd=[P*y**i%D for i in range(5)]
            cols=[y**14%D-3*rd[4]*pow(8,-1,p)+rd[3]*pow(8,-1,p),
                  -rd[2],-rd[1],-rd[0],(rd[4]+rd[3])*pow(2,-1,p)]
            matrix=nmod_mat([[int(col[i]) for col in cols] for i in (5,4,3,2,1)],p)
            if matrix.det():
                counts[2]+=1
                continue
            assert (m,z)==(14,1)
            piv=nmod_mat([[int(col[i]) for col in cols[:4]] for i in (5,4,3,2,1)],p)
            assert piv.rank()==4
            reduced,rank=matrix.rref()
            assert rank==4
            ee,l2,l1,l0=[(-int(reduced[i,4]))%p for i in range(4)]
            values=[v,c,b,a,tt,ee,l2,l1,l0,0,0,0]
            def high_row(s):
                values[9]=s
                values[11]=0
                values[11]=int(native[6](*values))
                return int(native[7](*values))
            offset=high_row(0)
            slope=(high_row(1)-offset)%p
            assert slope and high_row(-offset*pow(slope,-1,p)%p)==0
            a0=[int(f(*values)) for f in native]
            assert not any(a0[:8])
            values[10]=1
            a1=[(int(f(*values))-q)%p for f,q in zip(native,a0)]
            assert any((a0[i]*a1[j]-a0[j]*a1[i])%p for i in range(8,12) for j in range(i+1,12))
            counts[3]+=1
        assert tuple(counts)==wanted
        print(m,z,counts)


if __name__=='__main__':
    main()
