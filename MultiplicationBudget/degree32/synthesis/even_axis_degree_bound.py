"""An isolated-length cap on the complete critical even-head angular system."""
from fractions import Fraction
from math import prod
from even_axis_native import build


def main():
    ctx,f=build(None)
    x=list(ctx.gens())
    x[11]=f[6].subs({11:0})
    x[7]=f[7].compose(*x).subs({7:0})/2
    rows=[f[j].compose(*x) for j in (0,8,1,2,3,4,5,9,10,11)]
    # Original coordinates v,c,b,a,t,E,l2,l1,l0,S,T,d.
    weights=(5,4,3,2,6,0,2,0,4,2,4,0)
    degrees=[]
    for j,r in enumerate(rows):
        assert all(k[7]==k[11]==0 for k in r.to_dict())
        odd=set(sum(k[i] for i in (5,6,8)) for k in r.to_dict())
        assert max(odd)==int(j>=2)
        degrees.append(int(max(sum(i*j for i,j in zip(k,weights)) for k in r.to_dict())))
    assert degrees==[13,7,9,10,11,12,13,5,6,7]
    coefficients=[1]+[0]*5
    for d in degrees[2:]:
        for k in reversed(range(1,6)):
            coefficients[k]+=d*coefficients[k-1]
    for d in (2,4):
        for k in range(1,6):
            coefficients[k]-=d*coefficients[k-1]
    total=degrees[0]*degrees[1]*coefficients[5]
    covering=prod(w for i,w in enumerate(weights) if i in (0,1,2,3,4,9,10))
    assert total==119406105 and covering==5760
    assert Fraction(total,covering)==Fraction(2653469,128)
    print("All isolated native angular lengths, including the exceptional affine guards, sum to at most",total//covering)


if __name__=="__main__":
    main()
