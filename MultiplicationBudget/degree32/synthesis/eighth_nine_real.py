"""An S9 specialization with nine distinct real roots and a regular lift check."""
from flint import nmod_poly,nmod_mat
from sympy import Poly,Rational
from eighth_degree import a,b,c,u,v,h,k,n,r,H,K,N,S,A,check,sample
from eighth_weights import signed,src,dst
from quarter_jet import forward,det

PARAM={a:17,b:74,c:99,u:49,v:546,h:1162}
Y=[-259276012274836892341395,-108606468121121486818208,
   -6674971415839284285603,22163920575830356930,-2041403803620466734099959,
   -294095861724238667331749,1]

def inverse(P,t0):
    def mod(value): return int(value)%P
    cut={**PARAM,r:t0}
    kv=mod(K.subs(cut))*pow(mod(H.subs(cut)),-1,P)%P
    nv=mod(N.subs(cut))*pow(mod(S.subs(cut)),-1,P)%P
    matrix=A.subs({**cut,k:kv,n:nv})
    W=nmod_mat([[mod(z) for z in row] for row in matrix.tolist()],P)
    Yp=nmod_mat([[val%P] for val in Y],P)
    assert W.rank()==6
    U=nmod_mat(W.tolist()[:6],P)
    x,m,f,s1,s2,w=map(int,U.solve(nmod_mat(Yp.tolist()[:6],P)).entries())
    ee=17-t0-kv
    cc=74-t0*(17-t0)
    b0=cc-kv*ee
    beta=99-t0*cc
    j=49-2*nv
    fixed=[kv,0,0,t0,0,0,0,ee-t0,0,b0,beta,23-beta*kv,0,
           0,j,0,nv,0,0,0,186-beta*j,x,0,m,0,f,s1,s2,0,0,w]
    fixed=[z%P for z in fixed]
    def flat(xs):
        a0,a1,a2,a3=forward(xs)
        return a0[:-1]+a1+a2+a3
    expected=[[23,0,99,0,74,0,17,0,1],[186,0,1162,0,546,0,49,0],
              [0,Y[0],0,Y[1],0,Y[2],0,Y[3]],[0,Y[4],0,Y[5],0,Y[6],0]]
    value=flat(fixed)
    assert all((i-j)%P==0 for p0,q0 in zip(forward(fixed),expected) for i,j in zip(p0,q0))
    anti=[i for i,d in enumerate(src) if signed(d)]
    out=[i for i,d in enumerate(dst) if signed(d)]
    cols=[]
    for i in range(31):
        point=fixed[:];point[i]+=P
        cols.append([((v-w)//P)%P for v,w in zip(flat(point),value)])
    full=det(cols,P)
    M=nmod_mat([[cols[j][i] for j in anti] for i in out],P)
    oddY=nmod_mat([[int(dst[i]==5)] for i in out],P)
    tmp=fixed[:]
    for i,z in zip(anti,M.solve(oddY).entries()): tmp[i]=int(z)
    # C3=tmp[29], C6=tmp[21], C5=tmp[13], D10=tmp[23], D9=tmp[15]
    delta=(tmp[29]+2*tmp[23]*tmp[15]-3*tmp[21]*tmp[15]-3*tmp[13]*tmp[23]+4*tmp[21]*tmp[13])%P
    return full,int(M.det()),delta

def main():
    cols=sample(check())
    F0=sum((v0*C for v0,C in zip(Y,cols)),Poly(0,r))
    F=F0.primitive()[1]
    assert F.all_coeffs()==[9774288973941187406118,-631590246819431116414091,
        15909416769602560461141694,-191101408089708366487039592,
        947602855642271179584952152,1747765591820111012570043752,
        -43495748627452665155332443700,205108648319413708110549061444,
        -420933151275919765426138856720,327840833337541796423747286584]
    points=[-6,-5,3,Rational(19,6),4,8,11,14,16,20]
    assert all(F.eval(x)*(-1)**(i+1)>0 for i,x in enumerate(points))
    data=list(map(int,reversed(F.all_coeffs())))
    for P,typ in [(17,[9]),(11,[1,8]),(97,[2,7])]:
        poly=nmod_poly(data,P)
        fac=poly.factor()[1]
        assert poly.degree()==9 and all(k0==1 for _,k0 in fac)
        assert sorted(f.degree() for f,_ in fac)==typ
    assert F.eval(10)%103==0 and F.diff().eval(10)%103!=0
    assert inverse(103,10)==(15,40,96)
    assert int(F0.LC())%17!=0
    assert pow(int(F0.discriminant()),8,17)==1
    G=F0+2*cols[0]
    assert G.degree()==9 and int(G.LC())%17!=0 and pow(int(G.discriminant()),8,17)==16
    print("All nine roots real; arithmetic and geometric S9 certificates verified.")
    print("Determinants 15,40 and prefix guard 96 at r=10 mod 103.")


if __name__=="__main__":
    main()
