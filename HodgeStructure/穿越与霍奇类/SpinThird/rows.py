"""Exact restricted forms for the six synchronization dimensions."""
from itertools import product, combinations
from invariants import model, columns, M, P, OMEGA, degree, F
from sg_exterior import prod, scale, sumof, letters, q

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def apply(A, v):
    r = [None]*len(v)
    for j,(i,c) in enumerate(A):
        r[i] = scale(c, v[j])
    return tuple(r)


def add(*r):
    return tuple(sumof(*x) for x in zip(*r))


def mult(t, v):
    return tuple(scale(t,x) for x in v)


def pull(v, form):
    return sumof(*(scale(a, prod(*(v[j] for j in range(len(v)) if m >> j & 1)))
                   for m,a in form.items() if m >> len(v) == 0))


def dot(A, B):
    return sum(v * B.get(i, 0) for i, v in A.items())


def model_check(d, source, v):
    src = model(d, *source)
    dst = model(d, 1) if d==8 else [columns(p, 16) for p in P[:d]]
    def act(B, u):
        return tuple(sumof(*(scale(a*B[k.bit_length()-1][1],
                                   {1 << B[k.bit_length()-1][0]:1})
                             for k,a in row.items())) for row in u)
    w = v+({},)*(16-len(v))
    for A,B in zip(src,dst):
        # Pullback intertwines the action on one-form coefficients.
        assert tuple(scale(t, w[j]) for j,t in B) == act(A, w)


def rankmod(M, p=101):
    rows = {}
    for i,row in enumerate(M):
        z = {k:int(v)%p for k,v in row.items() if v%p}
        assert all(int(v)==v for v in row.values())
        while z:
            k = min(z)
            if k not in rows:
                u = pow(z[k], -1, p)
                rows[k] = {j:v*u%p for j,v in z.items()}
                break
            a = z[k]
            for j,v in rows[k].items():
                b = (z.get(j, 0)-a*v)%p
                if b:
                    z[j] = b
                else:
                    z.pop(j,None)
    return len(rows)


def active():
    H = [degree(v,4) for v in M]+[OMEGA]
    for size, diag in [(16,[F(112,9)]*8+[448]),
                       (8,[F(32,9)]*7+[0,126])]:
        B = [{k:v for k,v in f.items() if k >> size==0} for f in H]
        for i,x in enumerate(B):
            for j,y in enumerate(B):
                assert dot(x,y)==(diag[i] if i==j else 0)
    print("PASS active Gram matrices.")


def rows(d):
    u,v,w,z = (letters(i) for i in range(0,16,4))
    R,S,T = [columns(p,4) for p in q(u)[3:]]
    if d == 3:
        qv = [v,apply(R,v),apply(S,v),apply(T,v)]
        yield u
        for i in range(4):
            for k in (1,-1,2):
                yield add(u,mult(k,qv[i]))
        for i,j in combinations(range(4),2):
            yield add(u,qv[i],qv[j])
    if d == 4:
        for a,b,c,e in product((0,1,2),repeat=4):
            yield add(u,mult(a,v),mult(b,apply(R,v)),mult(c,w),mult(e,apply(R,w)))
    if d in (5,6):
        x,y,t = (u,v,w) if d==5 else (v,w,z)
        for a in range(5):
            for b in range(5-a):
                yield add(x,mult(a,y),mult(b,t))
        if d==5:
            yield u+apply(S,v)
            yield u+apply(S,w)
        else:
            yield ({},)*4+u
    if d in (7,8):
        size = 8 if d==7 else 16
        for a in range(5):
            for b in range(5-a):
                yield tuple({1<<i:1, 1<<(size+i):a, 1<<(2*size+i):b}
                            for i in range(size))


def check():
    active()
    for d,source in [(3,(2,0)),(4,(3,0)),(5,(3,0)),(6,(4,1)),(7,(3,0)),(8,(3,0))]:
        u,v,w,z = (letters(i) for i in range(0,16,4))
        if d<=5:
            active_row = u + apply(columns(P[4],4),v)
        elif d==6:
            active_row = v+u
        elif d==7:
            active_row = u+v
        else:
            active_row = u+v+w+z
        model_check(d,source,active_row)
        B = []
        for v in rows(d):
            clean_v = tuple({i:t for i,t in u.items() if t} for u in v)
            model_check(d,source,clean_v)
            B.append(pull(clean_v, OMEGA))
        r = rankmod(B)
        print(d,len(B),r)
        assert r == [19,36,17,16,15,15][d-3] >= 22-d
    print("131 PASS. All six models have enough independent rows.")


if __name__ == "__main__":
    check()
