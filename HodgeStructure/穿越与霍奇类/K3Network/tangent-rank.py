"""A full rank tangent direction at one plane sextic. Coefficients in Z/7."""
p=7
def mon(d):
    return [(d-i-j,i,j) for i in range(d+1) for j in range(d+1-i)]
def plus(t,u):
    return tuple(x+y for x,y in zip(t,u))
def minus(t,i):
    return tuple(x-int(i==j) for j,x in enumerate(t))
def reduce_to_span(vec,R):
    while vec:
        a=min(vec)
        if a not in R: break
        b=vec[a]
        for i,c in R[a].items():
            v=(vec.get(i,0)-b*c)%p
            if v: vec[i]=v
            else: vec.pop(i,None)
    return vec
def inject(vec,R):
    vec=reduce_to_span({i:c%p for i,c in vec.items() if c%p},R)
    if vec:
        a=min(vec)
        b=pow(vec[a],-1,p)
        R[a]={i:(b*c)%p for i,c in vec.items()}

def tryrank(f):
    R={}
    for a in mon(4):
        for i in range(3):
            v={plus(a,minus(b,i)):c*b[i] for b,c in f.items() if b[i]}
            inject(v,R)
    r0=len(R)
    for a in mon(3):
        inject({plus(a,(6,0,0)):1},R)
    return r0,len(R)-r0

# coordinates Z,X,Y. The line Z=0 is tangent at (0:1:0).
f={(0,4,2):1, (0,0,6):1, (1,5,0):1, (6,0,0):1, (3,0,3):1}
out=tryrank(f)
if out!=(45,10):
    raise ValueError(out)
print("Jacobian columns, deformation columns at degree 9:",out)
