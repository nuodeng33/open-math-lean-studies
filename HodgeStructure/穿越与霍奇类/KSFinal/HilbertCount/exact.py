"""Exact signed Hilbert-scheme counts. Python 3, no external packages."""
import csv
from pathlib import Path

def sigma(N):
    s = [0] * (N + 1)
    for k in range(1, N + 1):
        for j in range(k, N + 1, k):
            s[j] += k
    return s

def angular(N, r, sign):
    bs = []
    for j in range(2*r):
        b = [0] * (N + 1)
        for k in range(1, N + 2):
            t = k*(k-1)//2 + k*j
            if t > N:
                break
            a = 1 if k % 2 else -1
            b[t] += a
            if t + k <= N:
                b[t+k] -= a
        bs.append(b)
    out = [[] for _ in range(N + 1)]
    for i in range(r):
        for j in range(r):
            for s, (a, b) in enumerate(zip(bs[abs(i-j)], bs[i+j+1])):
                coeff = a - sign*b
                if coeff:
                    out[s].append((i, j, coeff))
    assert out[0] == [(i,i,1) for i in range(r)]
    return out

def coefficients(N, r, sign):
    # c[n] = [q^n] B(q)^{-1}, for the matrix B of angular entries.
    a = angular(N, r, sign)
    c = [[[int(i==j) for j in range(r)] for i in range(r)]]
    s = sigma(N)
    deriv = [0]
    out = [1]
    for n in range(1, N + 1):
        b = [[0]*r for i in range(r)]
        logtrace = 0
        for k in range(1, n + 1):
            for i, j, value in a[k]:
                v = c[n-k][j]
                logtrace += k * value * v[i]
                for l, x in enumerate(v):
                    b[i][l] -= value*x
        c.append(b)
        base = (2*r + (4 if sign==1 else 2)) * s[n]
        if sign == -1 and n % 2 == 0:
            base += 2*s[n//2]
        deriv.append(base + logtrace)
        q, rem = divmod(sum(deriv[k] * out[n-k] for k in range(1, n+1)), n)
        assert rem == 0
        out.append(q)
    return out

def partitions(budget, pos, bound, slots):
    yield []
    if slots:
        for v in range(1, min(bound, budget//pos) + 1):
            for row in partitions(budget-v*pos, pos+1, v, slots-1):
                yield [v]+row

def independent(N, r, odd):
    # Orthogonal branching and principal specialization of Schur functions.
    dim = 2*r + 1
    threshold = dim*(dim+1)//2 if odd else 0
    out = [0]*(N+1)
    for h in partitions((N-threshold)//2, 1, N, dim):
        shape = [2*x for x in h]
        if odd:
            shape = [x+1 for x in shape] + [1]*(dim-len(shape))
        lo = sum((i+1)*x for i,x in enumerate(shape))
        if lo > N:
            continue
        coeff = [1] + [0]*(N-lo)
        def multiply(j):
            for m in range(j, len(coeff)):
                coeff[m] += coeff[m-j]
        for j in range(1,len(coeff)):
            for _ in range(3):
                multiply(j)
        for i, length in enumerate(shape):
            for j in range(length):
                leg = sum(x>j for x in shape[i+1:])
                multiply(length-j+leg)
        for j,v in enumerate(coeff):
            out[lo+j] += v
    return out

def run(N=320,r=10):
    if not __debug__:
        raise RuntimeError('Run without -O')
    h = coefficients(N,r,1)
    d = coefficients(N,r,-1)
    assert all((a-b)%2==0 and a>=abs(b) for a,b in zip(h,d))
    plus = [(a+b)//2 for a,b in zip(h,d)]
    minus = [(a-b)//2 for a,b in zip(h,d)]
    dim = 2*r+1
    threshold = dim*(dim+1)//2
    assert not any(minus[:threshold]) and minus[threshold]==1
    for odd, seq in [(False,plus),(True,minus)]:
        check = independent((threshold if odd else 0) + 35, r, odd)
        assert seq[:len(check)] == check
    # Gram coordinates have no orthogonal relation below 2*T_(dim+1).
    upto = min(N, (dim+1)*(dim+2)-1)
    free = [1]+[0]*upto
    for k in range(1,upto+1):
        for _ in range(3+k//2):
            for n in range(k,upto+1):
                free[n] += free[n-k]
    assert plus[:upto+1] == free and min(d)>0
    path=Path(__file__).with_name('coefficients.csv')
    with path.open('w',encoding='utf8',newline='') as f:
        wr = csv.writer(f, lineterminator='\n')
        wr.writerow(['n','H','D','P_even','Q_odd'])
        wr.writerows(zip(range(N+1),h,d,plus,minus))
    print('checked', N, 'threshold',threshold)
    print('n, even, odd')
    for n in [0,1,2,threshold-1,threshold,threshold+1,threshold+2,N]:
        print(n,plus[n],minus[n])

if __name__=='__main__':
    run()
