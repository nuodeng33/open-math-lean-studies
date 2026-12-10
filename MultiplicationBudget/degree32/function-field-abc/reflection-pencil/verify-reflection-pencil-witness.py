"""Exact witness in F101[eps,delta]/(eps^2,delta^2), no sampling or floats."""
p=101
Z=(0,0,0,0); O=(1,0,0,0)
def add(x,y): return tuple((a+b)%p for a,b in zip(x,y))
def neg(x): return tuple((-a)%p for a in x)
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return ((a*e)%p,(a*f+b*e)%p,(a*g+c*e)%p,(a*h+b*g+c*f+d*e)%p)
def plus(*xs):
    out={}
    for x in xs:
        for i,z in x.items():out[i]=add(out.get(i,Z),z)
    return {i:z for i,z in out.items() if z!=Z}
def times(x,y):
    out={}
    for i,z in x.items():
        for j,w in y.items():out[i+j]=add(out.get(i+j,Z),mul(z,w))
    return {i:z for i,z in out.items() if z!=Z}
def scale(x,a):return {i:mul(z,a) for i,z in x.items()}
labels='H6 H5 H3 T10 T9 T6 T5 T3 E4 E2 E1 W0 W4 W2 W1 B8 B4 B2 B1 V0 V8 V4 V2 V1 R20 R12 R8 R4 R2 R1 R0'.split()
index=lambda s:int(s[1:])
odd=[s for s in labels if index(s)%2]
even=[s for s in labels if not index(s)%2]
assert len(even)==21 and len(odd)==10
def eval_F(v):
    m=lambda i,a:{i:a}
    part=lambda names:plus(*(m(index(s),v[s]) for s in names.split()))
    H=plus(m(8,O),part('H6 H5 H3'))
    t7=add(v['H3'],add(mul(v['H6'],add(v['T9'],neg(v['H5']))),
                      mul(v['H5'],add(v['T10'],neg(v['H6'])))))
    T=plus(m(12,O),m(7,t7),part('T10 T9 T6 T5 T3'))
    P=times(plus(H,part('E4 E2 E1')),plus(T,scale(H,v['W0']),part('W4 W2 W1')))
    Y=times(plus(P,scale(T,v['V0']),scale(H,v['V8']),part('V4 V2 V1')),
            plus(T,scale(H,v['B8']),part('B4 B2 B1')))
    Y=plus(Y,scale(P,v['R20']),scale(T,v['R12']),scale(H,v['R8']),part('R4 R2 R1 R0'))
    assert Y[32]==O and Y.get(31,Z)==Z
    return Y
row_e=list(range(0,31,2)); row_o=list(range(1,30,2))
cols=[]
for name in even+odd:
    v={s:((i+1)**2%p if s in even else 0,((i+2)**3+1)%p if s in odd else 0,
           int(s==name),0) for i,s in enumerate(labels)}
    Y=eval_F(v)
    cols.append([Y.get(i,Z)[2] for i in row_e]+[Y.get(i,Z)[3 if name in even else 2] for i in row_o])
M=[list(x) for x in zip(*cols)]
assert all(M[i][j]==0 for i in range(16) for j in range(21,31))
def rref(x):
    m=[r[:] for r in x];rank=0;det=1
    for j in range(len(m[0])):
        i=next((k for k in range(rank,len(m)) if m[k][j]%p),None)
        if i is None:continue
        if i!=rank:m[i],m[rank]=m[rank],m[i];det=-det
        v=m[rank][j]%p;det=det*v%p
        for k in range(rank+1,len(m)):
            a=m[k][j]*pow(v,-1,p)%p
            m[k]=[(x-a*y)%p for x,y in zip(m[k],m[rank])]
        rank+=1
        if rank==len(m):break
    return rank,det%p
assert rref(M)==(31,34)
assert rref([r[:21] for r in M[:16]])[0]==16
assert rref([r[21:] for r in M[16:]])[0]==10
print('PASS 31x31 determinant 34 mod101, even rank16, odd rank10, zero top-right block')
odd_block=[r[21:] for r in M[16:]]
keep=[]
for i,u in enumerate(odd_block):
    cand=keep+[i]
    if rref([odd_block[j] for j in cand])[0]==len(cand):
        keep=cand
    if len(keep)==10:break
rk,mn=rref([odd_block[j] for j in keep])
assert rk==10 and mn
print('selected odd powers',[row_o[j] for j in keep],'minor det mod101',mn)
