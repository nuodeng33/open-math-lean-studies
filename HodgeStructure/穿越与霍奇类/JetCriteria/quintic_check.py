"""Finite certificate for the plane quintic in the genus-five construction.
Python 3.10 or newer. No external packages, random choices or network access.
"""
from itertools import combinations_with_replacement, permutations, product
from math import comb

if not __debug__:
    raise SystemExit("Run without -O")

# Arithmetic on y^2=x^3+x^2-x over F3, in the basis x^i y^j, j=0 or 1.
def plus(*rows):
    out={}
    for row in rows:
        for k,v in row.items():
            out[k]=(out.get(k,0)+v)%3
    return {k:v for k,v in out.items() if v}

def neg(row):
    return {k:(-v)%3 for k,v in row.items()}

def times(u,v):
    parts=[]
    for (a,b),x in u.items():
        for (c,d),y in v.items():
            e=a+c
            if b+d==2:
                parts.append({(e+3,0):x*y,(e+2,0):x*y,(e+1,0):-x*y})
            else:
                parts.append({(e,b+d):x*y})
    return plus(*parts)

def eliminate(rows,cols):
    t=0
    piv=[]
    for i in range(cols):
        j=next((j for j in range(t,len(rows)) if rows[j][i]%3),None)
        if j is None: continue
        rows[t],rows[j]=rows[j],rows[t]
        p=rows[t]
        p[:]=[v*p[i]%3 for v in p]
        for j,u in enumerate(rows):
            if j!=t and u[i]%3:
                u[:]=[(a-u[i]*b)%3 for a,b in zip(u,p)]
        piv.append(i)
        t+=1
    return piv

def net():
    one={(0,0):1}; x={(1,0):1}; y={(0,1):1}
    t={(-1,1):1}; xi={(-1,0):1}
    a,b,c,d=y,x,plus(one,neg(t)),plus(one,xi)
    basis=[one,x,one,t]
    def term(i,j):
        if j==4:
            if i==4:
                z=[times(a,c),plus(times(b,c),times(a,d)),times(b,d)]
                return list(map(neg,z))
            if i<2: return [{},neg(times(basis[i],c)),neg(times(basis[i],d))]
            return [times(basis[i],a),times(basis[i],b),{}]
        ans=[{}, {}, {}]
        ans[i//2+j//2]=times(basis[i],basis[j])
        return ans
    ij=list(combinations_with_replacement(range(5),2))
    cols=[{(i,k):v for i,r in enumerate(term(l,h)) for k,v in r.items()}
          for l,h in ij]
    rows=[[u.get(k,0) for u in cols] for k in sorted(set.union(*(set(u) for u in cols)))]
    piv=eliminate(rows,15)
    assert len(piv)==12
    result=[]
    for j in range(15):
        if j in piv: continue
        vec=[-rows[piv.index(i)][j]%3 if i in piv else int(i==j) for i in range(15)]
        assert all(sum(u.get(k,0)*z for u,z in zip(cols,vec))%3==0
                   for k in set.union(*(set(u) for u in cols)))
        M=[[0]*5 for _ in range(5)]
        for (l,h),z in zip(ij,vec):
            M[l][h]+=z
            M[h][l]+=z
        result.append([[z%3 for z in row] for row in M])
    return result

def plane(M):
    D={}
    for p in permutations(range(5)):
        v=(-1)**sum(p[i]>p[j] for i in range(5) for j in range(i+1,5))
        for word in product(range(3),repeat=5):
            t=v
            for i,u in enumerate(word):t*=M[u][i][p[i]]
            if t:
                mon=tuple(word.count(i) for i in range(3))
                D[mon]=(D.get(mon,0)+t)%3
    return plus(D)

def monomials(n):
    return [(a,b,n-a-b) for a in range(n+1) for b in range(n+1-a)]

def smooth(D):
    coordinates={x:i for i,x in enumerate(monomials(10))}
    R=[]
    for j in range(3):
        for m in monomials(6):
            r=[0]*66
            for e,c in D.items():
                if e[j]:
                    k=tuple(m[i]+e[i]-int(i==j) for i in range(3))
                    r[coordinates[k]]=e[j]*c%3
            R.append(r)
    assert eliminate(R,66)==list(range(66))

def arithmetic(n):
    """Use the first primitive degree n polynomial in lexicographic order."""
    q=3**n
    digits=[[x//3**i%3 for i in range(n)] for x in range(q)]
    def encode(t):return sum(v*3**i for i,v in enumerate(t))
    for p in product(range(3),repeat=n):
        if not p[0]: continue
        x=1; exp=[]
        while True:
            exp.append(x)
            t=digits[x]
            x=encode([(u-v*t[-1])%3 for u,v in zip([0]+t,p)])
            if x==1: break
            assert x and len(exp)<q
        if len(exp)==q-1: break
    assert len(set(exp))==q-1 and 0 not in exp
    # Every nonzero element is now a power of the polynomial variable.
    log=[None]*q
    for i,x in enumerate(exp): log[x]=i
    mul=[[exp[(log[x]+log[y])%(q-1)] if x and y else 0 for y in range(q)] for x in range(q)]
    add=[[encode([(a+b)%3 for a,b in zip(u,v)]) for v in digits] for u in digits]
    return q,mul,add

def pointcount(D,n):
    q,mul,add=arithmetic(n)
    powers=[]
    for x in range(q):
        row=[1]
        for _ in range(5):row.append(mul[x][row[-1]])
        powers.append(row)
    def count(x,z):
        # Evaluate as a polynomial in the second variable for fixed x,z.
        coeff=[0]*6
        for (a,b,c),v in D.items():
            coeff[b]=add[coeff[b]][mul[v][mul[powers[x][a]][powers[z][c]]]]
        total=0
        for y in range(q):
            t=0; op=mul[y]
            for c in reversed(coeff):
                t=add[c][op[t]]
            total+=int(t==0)
        return total
    return sum(count(x,1) for x in range(q))+count(1,0)+int((0,5,0) not in D)

def frobenius(N):
    S=[3**(i+1)+1-c for i,c in enumerate(N)]
    a=[1]
    for i in range(6):
        t=-sum(S[j]*a[i-j] for j in range(i+1))
        assert t%(i+1)==0
        a.append(t//(i+1))
    P=a+[3**k*a[-1-k] for k in range(1,7)]
    Q=[]
    for i in range(7):
        Q.append(P[i]-sum(Q[j]*comb(6-j,(i-j)//2)*3**((i-j)//2)
                          for j in range(i-2,-1,-2)))
    back=[0]*13
    for i,b in enumerate(Q):
        for j in range(7-i):
            back[i+2*j]+=b*comb(6-i,j)*3**j
    assert P==back
    return P,Q

def trim(a,p):
    a=[x%p for x in a]
    while a and not a[-1]:a.pop()
    return a
def mod(a,b,p):
    a=trim(a,p)
    while len(a)>=len(b):
        t=a[-1]*pow(b[-1],-1,p)%p
        for j in range(1,len(b)+1):a[-j]=(a[-j]-t*b[-j])%p
        a=trim(a,p)
    return a
def gcd(a,b,p):
    a=trim(a,p);b=trim(b,p)
    while b:a,b=b,mod(a,b,p)
    return a
def mul(a,b,f,p):
    c=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return mod(c,f,p)
def fp(a,f,p):
    k=p;b=[1]
    while k:
        if k%2:b=mul(b,a,f,p)
        a=mul(a,a,f,p);k//=2
    return b
def fac(c,p):
    f=trim(c[::-1],p);df=trim([i*f[i] for i in range(1,len(f))],p)
    if len(gcd(f,df,p))>1:return []
    out=[]; x=[0,1]
    for d in range(1,len(f)):
        x=fp(x,f,p);y=(x+[0,0]).copy(); y[1]-=1
        cnt=len(gcd(f,y,p))-1-sum(v for v in out if d%v==0)
        assert cnt%d==0
        out.extend([d]*(cnt//d))
        if sum(out)==len(f)-1:return out

def main():
    # The elliptic equation is smooth and has six points over F3.
    assert gcd([0,2,1,1],[2,2],3) and len(gcd([0,2,1,1],[2,2],3))==1
    assert sum((y*y-x*x*x-x*x+x)%3==0 for x,y in product(range(3),repeat=2))+1==6
    M=net()
    print("Symmetric matrices",M)
    D=plane(M)
    smooth(D)
    print("Plane coefficients",sorted(D.items()))
    print("Gradient multiples in degree 10 span all 66 dimensions.")
    N=[pointcount(D,i) for i in range(1,7)]
    assert N==[4,4,22,64,224,784]
    print("Counts",N)
    P,Q=frobenius(N)
    print("P",P)
    print("Q",Q)
    assert P==[1,0,-3,-2,0,2,20,6,0,-54,-243,0,729]
    assert Q==[1,0,-21,-2,117,20,-88]
    types={17:([6],[6,6]),29:([1,5],[2,10]),37:([1,2,3],[1,1,3,3,4])}
    for p,shape in types.items():
        assert (fac(Q,p),fac(P,p))==shape
        print("Square-free pair/root cycle lengths",p,shape)
    print("PASS")
if __name__=="__main__":main()
