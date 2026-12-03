"""Odd-residue tests for a fixed mixed 2-adic face, using Laurent binomials over F2."""
from collections import Counter
from math import prod
from sympy import ZZ, factorint, n_order
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp
from even_axis_two_adic import active_faces


def lattice(rels,n):
    if not rels:return [[int(i==j) for j in range(n)] for i in range(n)],[0]*n
    mat=DomainMatrix.from_list(rels,ZZ)
    D,U,V=smith_normal_decomp(mat)
    assert U*mat*V==D
    assert abs(int(V.det()))==1 and abs(int(U.det()))==1
    diag=D.to_Matrix()
    orders=[]
    for j in range(n):
        d=abs(int(diag[j,j])) if j<len(rels) else 0
        if d:
            # In an odd-degree extension of F2, only primes with odd
            # multiplicative order of 2 can occur in the unit group.
            d=prod(int(l**e) for l,e in factorint(d).items() if l!=2 and int(n_order(2,l))%2==1)
        orders.append(d)
    return [list(map(int,r)) for r in V.to_Matrix().tolist()],orders


def transform(f,V,orders):
    n=len(orders);out={}
    for v in f:
        y=tuple(sum(v[i]*V[i][j] for i in range(n)) for j in range(n))
        key=tuple(x%d if d else x for x,d in zip(y,orders))
        if key in out:del out[key]
        else:out[key]=v
    return out


def close(polys):
    n=len(polys);rels=[]
    for step in range(30):
        V,orders=lattice(rels,n)
        short=[transform(f,V,orders) for f in polys]
        if any(len(f)==1 for f in short):return True,None
        new=[]
        for f in short:
            if len(f)==2:
                a,b=f.values();v=tuple(x-y for x,y in zip(a,b));new.append(v)
        if new:
            rels+=new;continue
        # Normalize each reduced row to contain 1. RREF provides additional
        # binomial consequences of sums of rows with the same leading term.
        basis={};new=[]
        for f in short:
            if not f:continue
            base=f[min(f)]
            arr=[tuple(x-y for x,y in zip(v,base)) for v in f.values()]
            cur=transform(arr,V,orders)
            while cur and max(cur) in basis:
                add=basis[max(cur)]
                for k,v in add.items():
                    if k in cur:del cur[k]
                    else:cur[k]=v
            if not cur:continue
            if len(cur)==1:return True,None
            if len(cur)==2:
                a,b=cur.values();new.append(tuple(x-y for x,y in zip(a,b)))
            basis[max(cur)]=cur
        if new:rels+=new;continue
        return False,(orders,short,V)
    raise RuntimeError("binomial refinement failed to stabilize")


def main():
    T,hp,groups=active_faces();stats=Counter();rest=[]
    for key,faces in hp.items():
        if key[0]%2==0:continue
        polys=[[T[i][j] for j in row] for i,row in enumerate(faces)]
        bad,data=close(polys)
        if bad:
            stats['impossible']+=1;stats['impossible_volume']+=groups[key]
        else:
            orders,short,V=data
            stats['residual'+str(orders.count(0))]+=1
            rest.append((key,groups[key],orders,[len(f) for f in short if f]))
    print(stats,flush=True)
    for r in rest:print(r)
if __name__=="__main__":
    main()
