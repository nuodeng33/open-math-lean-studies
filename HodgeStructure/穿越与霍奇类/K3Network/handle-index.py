"""Exact integer checks of the two local matrices in 69-exact-index.md."""
if not __debug__:
    raise SystemExit("Run without Python -O.")

def det(A):
    a=[row[:] for row in A]
    last=sign=1
    for i in range(len(a)):
        k=next((k for k in range(i,len(a)) if a[k][i]),None)
        if k is None:return 0
        if k!=i:a[k],a[i]=a[i],a[k];sign=-sign
        for p in range(i+1,len(a)):
            for q in range(i+1,len(a)):
                nn=a[p][q]*a[i][i]-a[p][i]*a[i][q]
                assert nn%last==0
                a[p][q]=nn//last
        last=a[i][i]
    return last*sign


# Coordinates are binary strings.  Adjacent bit flips anticommute in each pair.
def act(x,i):
    return (x^(1<<i), -1 if i%2 and x&(1<<(i-1)) else 1)
def gen(n,x):
    return [int(i==x) for i in range(n)]
def app(v,i):
    w=[0]*len(v)
    for x,a in enumerate(v):
        j,c=act(x,i);w[j]=c*a
    return w
def sub(v,w):
    return [a-b for a,b in zip(v,w)]

# Coordinates in the negative integral lattice retain one coefficient per orbit.
def single(v):
    return [x for i in [0,1] for j,x in enumerate(sub(v,app(v,i))) if j<act(j,i)[0]]

# Quotient coordinates retain the signed difference for each orbit of AB.
def tri(v,w):
    out=[]
    for i in [0,1]:
        for j in [2,3]:
            x=sub(sub(v,app(v,i)),app(sub(w,app(w,j)),i))
            z=app(app(x,j),i)
            for p,r in enumerate(sub(x,z)):
                if p<act(act(p,i)[0],j)[0]:out.append(r)
    return out

# Bareiss accepts the list of columns since determinant is invariant under transpose.
a=[single(gen(4,k)) for k in range(4)]
b=[tri(gen(16,k),gen(16,k-16)) for k in range(32)]
assert len(a)==4 and all(len(t)==4 for t in a)
assert len(b)==32 and all(len(t)==32 for t in b)
da=abs(det(a))
db=abs(det(b))
assert da==2 and db==2**32
print("single:",len(a),da)
print("triple:",len(b),db)
g=10
m=2**(2*g)
k=(g-2)//2
tests=2*g+4*k
assert tests*(m//2)==(2*g-2)*m==18874368
single_log=(da.bit_length()-1)*(m//4)
triple_log=(db.bit_length()-1)*(m//16)
exponent=k*triple_log+m-g*single_log
assert exponent==6815744
print("tests:",tests,"rank:",tests*(m//2))
print("integral exponent:",exponent)
