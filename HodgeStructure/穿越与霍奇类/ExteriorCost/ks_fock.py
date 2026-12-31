"""Nine-cube lower recurrence and the explicit rank-386 two-column example."""
if not __debug__:
    raise RuntimeError('Use a checked interpreter.')


def lower(d):
    f=[0,1]
    for i in range(d):
        q=1<<i
        g=[]
        for n in range(2*q+1):
            g.append(min(max(f[a],n-a)+max(f[n-a],a)
                         for a in range(max(0,n-q),min(q,n)+1)))
        f=g
    return f

f=lower(9)
assert f==sorted(f)
assert f[129]==256 and f[256]==382
assert min(f[k]-k for k in range(129,257))==126
print("Nine-cube recurrence PASS", f[129], f[256])

# Coordinates (mask, column), mask bit zero is the distinguished factor.
def forms():
    for x in range(256):
        n=x.bit_count()
        if n<=3:
            yield {(2*x+1,0):1}
            yield {(2*x,1):1}
        if n<=2:
            yield {(2*x,0):1}
            yield {(2*x+1,1):1}
        elif n<=4:
            yield {(2*x,0):1,(2*x+1,1):1}

def apply(v,j): # j=0 is parity, + / - are creation / annihilation.
    if j==0:
        return {key:a*(-1)**key[0].bit_count() for key,a in v.items()}
    bit=1<<(abs(j)-1)
    return {(m^bit,k):a*(-1)**(m&(bit-1)).bit_count()
            for (m,k),a in v.items() if bool(m&bit)==(j<0)}

def rank(vs):
    basis={}
    for v in vs:
        v=dict(v)
        while v:
            p=min(v)
            if p not in basis:
                basis[p]=v
                break
            w=basis[p]
            a,b=v[p],w[p]
            v={x:c for x in v.keys() | w.keys()
               if (c:=b*v.get(x,0)-a*w.get(x,0))}
    return len(basis)

assert rank(forms())==386
assert rank(apply(v,j) for v in forms() for j in range(-9,10))==638
for L in ((1,0),(0,1),(1,1)):
    def projected(v):
        u={}
        for (m,k),a in v.items():
            u[m]=u.get(m,0)+a*L[k]
        return {m:a for m,a in u.items() if a}
    assert rank(projected(v) for v in forms())==256
print("Two-column ranks PASS", 386,638)
