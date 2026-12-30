"""Exhaustion for the finite part of the four-residue orientation lemma.
The only integer operations are exact. No Sage, NumPy or floating point.
"""
from math import isqrt
import sys


def primes(upper):
    for p in range(3,upper+1,2):
        if all(p%d for d in range(3,isqrt(p)+1,2)):
            yield p


def group(p):
    for a in range(1,p):
        out=[1]
        for j in range(1,p-1):
            out.append(out[-1]*a%p)
        if len(set(out))==p-1:
            return out
    raise AssertionError(p)


def normalized(p):
    # A nonzero first entry may be scaled to 1. Sorting gives one of
    # these tuples. Comparing the four choices of first entry leaves
    # exactly the lexicographic minimum under all units and permutations.
    inv=[0]+[pow(a,-1,p) for a in range(1,p)]
    for b in range(1,p):
        for c in range(b,p):
            d=(-1-b-c)%p
            if d<c:
                continue
            e=(1,b,c,d)
            for a in e[1:]:
                if tuple(sorted([x*inv[a]%p for x in e]))<e:
                    break
            else:
                yield e


def exhaustive(p):
    units=group(p)
    half=(p-1)//2
    length=(1<<half)-1
    # bit j indicates whether the least positive residue is odd.
    parity=[0]+[sum(((a*u%p)&1)<<j for j,u in enumerate(units[:half]))
                for a in range(1,p)]
    def sign(e):
        return tuple(sum(x*u%p for x in e)//p-2 for u in units)

    def fingerprint(mask):
        # Only a rejection filter. Equal cyclic words have equal keys.
        twice=mask | (mask<<half)
        return mask.bit_count(), tuple((mask&(twice>>j)).bit_count() for j in range(1,7))

    def rotations(a,b):
        pair=a+a
        pos=pair.find(b)
        while 0<=pos<half:
            yield pos
            pos=pair.find(b,pos+1)

    def compare(e1,e2,sh):
        f=sign(e1)
        g=sign(e2)
        r=f[sh:]+f[:sh]
        assert all(abs(a)==abs(b) for a,b in zip(r,g))
        if r!=g and any(a!=-b for a,b in zip(r,g)):
            exceptions.append((e1,e2,units[sh]))

    seen={}
    total=balanced=0
    exceptions=[]
    for e in normalized(p):
        total+=1
        a,b,c,d=e
        mask=parity[a]^parity[b]^parity[c]^parity[d]
        # Since p is odd and ages are 1,2,3, this is precisely the
        # indicator of absolute signed age one. It has period half.
        if mask==0:
            balanced+=1
            continue
        assert mask!=length
        word=format(mask,'0%db'%half)[::-1]
        for sh in rotations(word,word):
            if sh:
                compare(e,e,sh)
        cluster=seen.setdefault(fingerprint(mask),[])
        for prev,other in cluster:
            for sh in rotations(prev,word):
                compare(other,e,sh)
        cluster.append((word,e))
    return total,balanced,exceptions


def main(limit):
    count=balanced=0
    bad=[]
    plist=list(primes(limit))
    for p in plist:
        size,zero,exceptions=exhaustive(p)
        count+=size
        balanced+=zero
        if exceptions:
            print(p,len(exceptions),'failing shifts',flush=True)
            for x in exceptions:
                print(x,flush=True)
            bad.append(p)
    print('primes',len(plist),'limit',limit,'last',plist[-1])
    print('normalized tuples',count,'balanced',balanced,'exceptions at',bad)
    assert bad==([29] if limit>=29 else [])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must stay enabled.')
    main(int(sys.argv[1]) if len(sys.argv)>1 else 864)
