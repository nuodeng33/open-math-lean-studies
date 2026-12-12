"""Integer checks for EQUALITY-ONLY-CARRIES.md. Not a PA proof generator."""
from itertools import product
from random import Random


def system(b, p, s):
    n = len(b)-1
    q = [1]
    incoming = [[] for _ in b]
    for k in range(1, n+1):
        t = p[k]
        q.append(b[k]*q[k-1]+(q[t] if t is not None else 0))
        if t is not None:
            assert 0 <= t < k-1
            incoming[t].append(k)
    B = [0]*len(b)
    for j in range(n, 0, -1):
        crossing = sum(B[k]*q[p[k]] for k in range(j+1, n+1)
                       if p[k] is not None and p[k]<j)
        B[j] = (sum(a*w for a,w in zip(s[:j],q[:j]))+crossing)//q[j]
    total = 0
    for j in range(1, n+1):
        total += s[j-1]*q[j-1]
        total += sum(B[k]*q[j-1] for k in incoming[j-1])
        if p[j] is not None:
            total -= B[j]*q[p[j]]
        assert B[j]*q[j] <= total < (B[j]+1)*q[j]
    return q, B, incoming


def trial(b, p, s, d, sy):
    q, B, incoming = sy
    n = len(b)-1
    D = sum(x*w for x,w in zip(d,q,strict=True))
    C = [0]*(n+2)
    accepted, large = True, 0
    for j in range(n, -1, -1):
        assert abs(d[j])<=s[j]
        u = d[j]+sum(C[k] for k in incoming[j])
        N = 1+B[j]+s[j]+sum(B[k] for k in incoming[j])
        if j<n:
            N += B[j+1]
            if b[j+1]>N:
                large += 1
                if C[j+1]:
                    assert abs(u+b[j+1]*C[j+1])>B[j] or not accepted
                    accepted = False
            u += b[j+1]*C[j+1]
        C[j] = u
        if abs(u)>B[j]:
            accepted = False
        cut = u*q[j]+sum(d[i]*q[i] for i in range(j))
        cut += sum(C[k]*q[p[k]] for k in range(j+1,n+1)
                   if p[k] is not None and p[k]<j)
        assert cut == D
    assert C[0] == D
    assert (D == 0) == accepted
    return int(accepted), large


def exhaustive():
    total = zero = big = 0
    for edges in product([(1,None),(1,0),(2,None),(2,0),(3,0)], repeat=3):
        b = [0, 2] + [a for a,_ in edges]
        p = [None,None]+[j if x is not None else None for j,(_,x) in enumerate(edges)]
        s = [1]*5
        sy = system(b,p,s)
        for d in product((-1,0,1),repeat=5):
            ok, count = trial(b,p,s,d,sy)
            total += 1
            zero += ok
            big += count
    return total, zero, big


def stress():
    rng = Random(4268)
    total = mass = huge = 0
    for adjacent in (False, True):
        for n in (2, 7, 41, 150):
            for _ in range(12):
                b, p = [0], [None]
                for k in range(1, n+1):
                    if adjacent:
                        b.append(rng.choice([1,1,1,2,5,7]))
                        p.append(k-2 if k>=2 and (b[k]==1 or rng.randrange(2)) else None)
                    else:
                        b.append(rng.choice([3,4,4,7]))
                        p.append(rng.randrange(k-1) if k>=2 and rng.randrange(4) else None)
                d = [0]*(n+1)
                for k in range(1,n+1):
                    x = rng.choice([-1,0,1])
                    d[k] += x
                    d[k-1] -= x*b[k]
                    if p[k] is not None:
                        d[p[k]] -= x
                s = [abs(x)+rng.randrange(5) for x in d]
                sy = system(b,p,s)
                assert sum(sy[1]) <= (12 if adjacent else 1)*sum(s)
                mass += sum(sy[1])
                assert trial(b,p,s,d,sy)[0] == 1
                d[0] += 1
                s[0] += 1
                assert trial(b,p,s,d,system(b,p,s))[0] == 0
                total += 2
    for k in (10, 100, 1000):
        b = [0,2,1 << k,3]
        p = [None, None,0,0]
        s = [3,2,1,1]
        sy = system(b,p,s)
        for d in product((-1,0,1), repeat=4):
            huge += trial(b,p,s,d,sy)[1]
    return total, mass, huge


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("signed arrays, equalities, large multipliers", exhaustive())
    print("long tests, total carry budgets, very large quotient tests", stress())
