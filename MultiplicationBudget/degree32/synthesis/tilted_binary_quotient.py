"""The translation-invariant sextic and its full ordered quotient in characteristic two."""
from collections import Counter
from itertools import combinations
from functools import reduce
from operator import xor
from flint import nmod_mpoly_ctx


def main():
    counts=Counter()
    for subset in combinations(range(16),6):
        shift=reduce(xor,subset)
        count=0 if not shift else sum((x^shift) in subset for x in subset)//2
        counts[count]+=1
    assert counts=={0:448,1:6720,3:840}

    ring=nmod_mpoly_ctx.get(('x','a','v','t','S','K'),2)
    x,a,v,t,S,K=ring.gens()
    z=x*x+x
    Q=z**3+a*z*z+v*z+t
    H=(z+a)*Q
    U=a*a+v
    J=a*v+t
    assert H==z**4+U*z*z+J*z+a*t
    omega=1+U**2
    f=H**2+omega*H
    assert all(m[0] in (0,1,2,4,16) for m in f.to_dict())
    factor=(z+a)*(H+omega)
    assert f==Q*factor
    assert x**4+S*x**2+(S+1)*x+K==z**2+(S+1)*z+K
    print('Nonzero-trace packets have one or three pairs; the original quotient descends to z=x^2+x.')


if __name__=='__main__':
    main()
