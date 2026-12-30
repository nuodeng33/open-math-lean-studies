"""The 233-place comparison, using only elementary integer operations."""
import sys
from collections import Counter
from hashlib import sha256

sys.dont_write_bytecode = True
from check_orientation import prime, generator, representatives, counts

p = 233
r = 299977
z = 122465


def labels(v):
    data = [sum(v[k]*pow(z,i*k,r) for k in range(29))%r for i in range(1,29)]
    out = []
    for j in range(14):
        b = (data[j]*data[27-j])%r
        c = pow(b*(b-4*p),(r-1)//2,r)
        assert c in (0,1,r-1)
        out.append(c if c<2 else -1)
    return out


def same_orbit_test(signs):
    for i in range(1,15):
        for a in range(1,7):
            j = i*pow(16,a,29)%29
            j = min(j,29-j)
            if signs[i-1]*signs[j-1]==-1:
                return i,j
    return None


def harmonic(w,t):
    return (w[0]==w[1] and 2*t%p==1) or (w[0]==w[1]==w[2] and t in (2,p-1))


def audit():
    assert __debug__
    assert prime(p) and prime(r) and 1<z<r and pow(z,29,r)==1
    assert pow(16,7,29)==1
    print("reduction, generator, test prime, phase",p,generator(p)[0],r,z)
    counts_by_tag=Counter()
    total=0
    digest=sha256()
    for w in representatives():
        kept=[]
        for t in range(2,p):
            v=counts(p,w,t)
            s=labels(v)
            s0=same_orbit_test(s)
            total+=1
            assert (s0 is None)==harmonic(w,t), (w,t,s0)
            if s0 is None:
                kept.append(t)
            else:
                counts_by_tag[s0]+=1
            digest.update(bytes(i+1 for i in s))
        print(w,kept)
    print("total",total,"excluded",sum(counts_by_tag.values()),
          "left",total-sum(counts_by_tag.values()))
    print("signs, encoded as 0,1,2 for -1,0,1",digest.hexdigest())


if __name__=="__main__":
    audit()
