from flint import fmpq as F, fmpq_mpoly_ctx
def rows():
    ctx=fmpq_mpoly_ctx.get(('P','Q','U','V'));P,Q,U,V=ctx.gens()
    A=2*P+U/3;B=2*Q+V/3;k=P-U/2;l=Q-V/2;W=-2*U*V/3;H=W+56*P*Q
    chi=W/3+5*U*V/18+P*B+Q*A-2*P*Q
    N=6;one=F(1);zero=F(0)
    def at(i,v):
        return [v if k==i else zero for k in range(N)]
    def add(a,b):return [x+y for x,y in zip(a,b)]
    def sub(a,b):return [x-y for x,y in zip(a,b)]
    def fj(q,a):return [z*q for z in a]
    def mul(a,b):return [sum((a[k]*b[i-k] for k in range(i+1)),zero) for i in range(N)]
    def div_series(f,g,n):
        z=[]
        for i in range(n+1):
            a=f[i] if i<len(f) else at(0,0)
            for j in range(1,min(i+1,len(g))): a=sub(a,mul(g[j],z[i-j]))
            z.append(a)
        return z
    c={8:at(0,1),6:at(2,A),5:at(3,B),4:at(0,1),3:at(5,chi),2:at(2,A-k-2*U/3),1:at(3,B-l-2*V/3),0:at(0,F(5,12))}
    C=[c.get(i,at(0,0)) for i in range(9)]
    yy={32:at(0,1),30:at(2,8*P),29:at(3,8*Q),27:at(5,H)}
    yy=[yy.get(i,at(0,0)) for i in range(33)]
    M=[];rat=div_series(yy[::-1],C[::-1],12)
    for j in range(13):
        a=rat[j]
        for i in range(1,j):a=sub(a,mul(M[i],M[j-i]))
        M.append(fj(F(1,2),a) if j else at(0,1))
    M=M[::-1]
    assert M[4][0]==F(1,6)
    assert M[2][2]==k*M[4][0] and M[1][3]==l*M[4][0]
    assert M[0][0]==0
    def proj(f):
        f=f[:]+[at(0,0) for i in range(max(0,12-len(f)))]
        for j in reversed(range(len(f)-12)):
            for i in range(12):f[i+j]=sub(f[i+j],mul(f[j+12],M[i]))
        for i in (6,5,3):f[i]=sub(f[i],mul(f[8],C[i]))
        return [f[i][e] for i,e in [(11,5),(9,3),(7,5),(6,2),(5,3),(3,5)]]
    def prod(f,g):
        a=[at(0,0) for i in range(len(f)+len(g)-1)]
        for j,v in enumerate(f):
            for i,z in enumerate(g):a[i+j]=add(a[i+j],mul(v,z))
        return a
    L=[at(0,0),at(3,l),at(2,k),at(0,0),at(0,1)]
    out=[proj(yy)]
    for p in (C,L,[at(0,0),at(0,0),at(2,1)],[at(0,0),at(3,1)]):
        out.append(proj(prod(C,p)))
    return ctx,list(map(list,zip(*out)))
def small_shifts():
    from quartic_zero_quintic import native_support,prove_weight,model
    ctx,rows=native_support()
    # The B coefficient is only assumed integral on this chart.
    weights=[{tuple(map(int,m[:5]))+(0,) for m in f.to_dict()} for f in rows]
    H,P,R,G,J=[tuple(int(i==j) for i in range(6)) for j in range(5)]
    def add(*x):return tuple(map(sum,zip(*x)))
    def diff(x,y):return tuple(a-b for a,b in zip(x,y))
    def ge(x,y):return (diff(x,y),False)
    def gt(x,y):return (diff(x,y),True)
    def check(n,low,keep,co):
        for m in weights[n]-set(keep):prove_weight(tuple(co),diff(m,low))
    base=[gt(H,P),(P,True),(R,True),ge(G,P),(J,False)]
    p2=add(P,P);r2=add(R,R);pr=add(P,R);rrr=add(R,R,R);prr=add(P,R,R)
    for bound,other in ((p2,prr),(prr,p2)):
        # For the B-unit chart without g=O(p), inspect the affine terms
        # after setting the two low shifts to zero in both rows.
        for n in (2,4):
            for m in weights[n]:
                if m[3] or m[4] or m in (bound,other):continue
                prove_weight(tuple(base[:3]+[ge(other,bound)]),diff(m,bound))
        check(2,J,[J],base+[ge(other,bound),gt(bound,J)])
    # If g is stronger than both r and p², r=O(p), so j=O(p²).
    check(0,add(P,G),[add(P,G)],base+[gt(R,G),gt(p2,G),ge(J,p2)])
    # A contradiction when r dominates p² gives r,g,j=O(p²).
    for bound,other in ((p2,prr),(prr,p2)):
        co=base+[gt(p2,R),ge(G,R),ge(other,bound),ge(J,bound)]
        for low,second in ((pr,rrr),(rrr,pr)):
            check(1,low,[pr,rrr],co+[ge(second,low)])
    co=base+[ge(P,r2),ge(r2,P),ge(J,p2)]
    for n in (0,3):
        check(n,rrr,[pr,rrr],co)
    co=base+[ge(R,p2),ge(G,p2),ge(J,p2)]
    for n,wt,keep in [(0,add(p2,P),[add(P,R),add(P,G)]),
                      (1,add(p2,P),[add(P,R),add(P,J)]),
                      (2,p2,[J])]:
        check(n,wt,[wt]+keep,co)
    # These last coefficients include all physical translations, not a
    # specialization of the independent high targets.
    from flint import fmpq_mpoly_ctx
    C=fmpq_mpoly_ctx.get(('p','r','g','j','P','Q','U','V'))
    p,r,g,j,P,Q,U,V=C.gens();o=C.constant(0)
    A=2*P+U/3;B=2*Q+V/3;Y27=56*P*Q-2*U*V/3
    F=A-2*U/3;K=B-2*V/3;I=2*P*Q-(P*V+Q*U)/3-U*V/6
    _,source=model()
    def initial(i,arg_r,arg_g,arg_j,deg):
        f=source[i].compose(o,p,arg_r,arg_g,arg_j,A,B,8*P,8*Q,Y27,F,K,I,ctx=C)
        return C.from_dict({(0,)+m[1:]:v for m,v in f.to_dict().items() if m[0]==deg})
    # Replace p with -r²/3 after obtaining this ratio from row 5.
    args=[o,-p*p/3,p,o,o,A,B,8*P,8*Q,Y27,F,K,I]
    f=source[3].compose(*args,ctx=C)
    cf=C.from_dict({(0,)+m[1:]:v for m,v in f.to_dict().items() if m[0]==3})
    assert cf==-8*U*V/9
    assert initial(0,r*p*p,g*p*p,j*p*p,3)==4*U*r-4*g-8*U/3
    assert initial(1,r*p*p,g*p*p,j*p*p,3)==4*V*r-4*j-8*V/3
    assert initial(2,r*p*p,g*p*p,j*p*p,2)==2*j
    print("The remaining large-radius divisor can only tend to the marked mean, with r/p²=2/3.")

if __name__=="__main__":
    small_shifts()
    from quartic_scale_jet import determinant
    ctx,m=rows();P,Q,U,V=ctx.gens()
    assert determinant(m[:5])==-2*U**2*V**3/243
    print("The five-column odd/even incidence minor is -2*U²*V³/243.")
