"""Simple native degree-nine residue and an original Laurent-equation Hensel step."""
from itertools import combinations
from flint import fmpq_poly as Poly, nmod_poly, nmod_mat
from quartic_weak_axes import nonic,determinant


def residue():
    ctx,matrix,minors,ninth=nonic();x=Poly([0,1])
    def univar(h):
        return Poly([h.to_dict().get((0,j,0,0,0,0,0,0),0) for j in range(1+int(h.degrees()[1]))])
    n=univar(ninth)
    def inverse(h):
        g,a,_=h.xgcd(n);assert g==1;return a%n
    linear=next(h for h in minors if h.degrees()[2]==1)
    iv=-univar(linear.subs({2:0}))*inverse(univar(linear.derivative(2)))%n
    def at(h):
        return sum((a*x**e[1]*iv**e[2] for e,a in h.to_dict().items()),Poly([]))%n
    assert all(not at(h) for h in minors)
    v=[(-1)**k*at(determinant([[matrix[l][j] for j in range(4) if j!=k] for l in (0,1,2)])) for k in range(4)]
    B,l,V,j=v
    assert all(not (sum((at(a)*b for a,b in zip(row,v)),Poly([]))%n) for row in matrix)
    deriv=[(at(h.derivative(1)),at(h.derivative(2))) for h in minors]
    assert any((a*d-b*c)%n for (a,b),(c,d) in combinations(deriv,2))
    Y=3*B+2*l
    eta=(B-2*l)*inverse(4*V)%n
    rho=(Poly([1])/3-eta+inverse(9*(1-2*eta)))%n
    assert all(t%n for t in (Y,V,iv,3*eta-1,2*eta-1,8-90*rho*eta))
    sturm=[n,n.derivative()]
    while sturm[-1].degree()>0:sturm.append(-(sturm[-2]%sturm[-1]))
    def variations(values):
        nonzero=[a for a in values if a]
        return sum(a*b<0 for a,b in zip(nonzero,nonzero[1:]))
    signature=[variations([h.leading_coefficient()*(-1)**h.degree() for h in sturm]),
               variations([h(0) for h in sturm]),variations([h(1) for h in sturm]),
               variations([h.leading_coefficient() for h in sturm])]
    assert signature==[5,5,4,4]
    print('Exact nonic checks: true projective kernel, all angular guards, two independent minor gradients.')
    print('Sturm variations at -inf, 0, 1, +inf:',signature)
    return n,iv,[a*inverse(Y)%n for a in v],rho,eta


class Laurent:
    """Finite F_p Laurent polynomials. Offset multiplication is exact."""
    prime=1009
    def __init__(self,data=0,offset=0):
        if isinstance(data,Laurent):self.poly,self.lo=data.poly,data.lo;return
        if not isinstance(data,nmod_poly):data=nmod_poly([int(data)],self.prime)
        self.poly,self.lo=data,offset
    def __add__(self,w):
        w=Laurent(w);lo=min(self.lo,w.lo)
        return Laurent(self.poly.left_shift(self.lo-lo)+w.poly.left_shift(w.lo-lo),lo)
    __radd__=__add__
    def __neg__(self):return Laurent(-self.poly,self.lo)
    def __sub__(self,w):return self+(-Laurent(w))
    def __rsub__(self,w):return (-self)+w
    def __mul__(self,w):
        w=Laurent(w);return Laurent(self.poly*w.poly,self.lo+w.lo)
    __rmul__=__mul__
    def __truediv__(self,w):return self*pow(int(w),-1,self.prime)
    def __pow__(self,n):return Laurent(self.poly**n,n*self.lo)
    def coefficient(self,n):return int(self.poly[n-self.lo]) if n>=self.lo else 0
    def lowest(self):return next((k+self.lo for k,a in enumerate(self.poly) if a),10**9)


def orig(v):
    A,B,S,U,V,c,r,alpha,j,b=v;x=Laurent(1,1);q=Laurent(1,-1);s=S*q*q
    # A deterministic frozen-target sample; the active coefficient is restored from its remainder.
    yy=[Laurent((13+7*n+3*n*n)%97) for n in range(33)]
    yy[32]=Laurent(1);yy[31]=yy[10]=Laurent(0);yy[30]=Laurent(8);yy[29]=Laurent(9);yy[27]=Laurent(67)
    k=(yy[30]-3*A)/2;l=(yy[29]-3*B)/2;d10=A+k;d9=B+l
    chi=(yy[27]-4*A*d9-4*B*d10+4*A*B-2*d10*d9)/3
    h=chi-A*l-B*k+2*k*l
    def div(a,b):
        result=[]
        for n in range(18):result.append(a[n]-sum((result[n-j]*b[j] for j in range(1,n+1)),Laurent()))
        return result
    def series(c2,c1):
        C=[Laurent(1),Laurent(),A,B,s,chi,c2,c1]+[Laurent()]*10
        rat=div(yy[::-1][:18],C);W=[Laurent(1)]
        for n in range(1,18):W.append((rat[n]-sum((W[j]*W[n-j] for j in range(1,n)),Laurent()))/2)
        T=div(W,C);H=div([sum((C[j]*C[n-j] for j in range(n+1)),Laurent()) for n in range(18)],W)
        return C,W,T,H
    raw=series(Laurent(),Laurent())[2];C,W,T,H=series(2*(raw[6]-s*U)/3,2*(raw[7]-s*V)/3)
    sigma=-(T[9]+k*T[7]+l*T[6])/2;t=c*s*s
    e2=-W[14]-q*q*H[6]/2;e1=-W[15]-q*q*H[7]/2
    D0=[W[12-n]+(q*C[8-n] if n<=8 else 0)+(q*q*H[4-n]/2 if n<=4 else 0) for n in range(13)]
    D=D0[:];d8=D[8];D[4]=r*d8**2;D[2]=k*D[4]+alpha*s**3*x;D[1]=l*D[4]+j*d8**2;D[0]=b*d8**3
    high=[(h*q*q+2*W[13])*x**4,(W[17]+q*q*H[9]/2-l*e2-k*e1+sigma*t)*x**6,
          (q*(D[2]-D0[2]-k*(D[4]-D0[4]))-e2-t*T[6]/2)*x**6,
          (q*(D[1]-D0[1]-l*(D[4]-D0[4]))-e1-t*T[7]/2)*x**6]
    rem=yy[:]
    for n in range(32,11,-1):
        for k in range(12):rem[n-12+k]-=rem[n]*D[k]
    for n,k in ((6,A),(5,B),(3,chi)):rem[n]-=rem[8]*k
    return high+[rem[n]*x**((29-n)//2) for n in (3,5,7,9,11)]+[rem[6]*x**13],-rem[10]*x**11


def sample(data):
    n,iv,vec,rho,eta=data
    for p in (1009,1013,1019,1021,1031,1033,1039):
        cv=lambda f:nmod_poly([int(z.p)*pow(int(z.q),-1,p)%p for z in f],p)
        roots=cv(n).roots()
        if not roots:continue
        rt=int(roots[0][0]); at=lambda f:int(cv(f)(rt));inv=lambda a:pow(a%p,-1,p)
        try:
            B,l,V,j=(at(f)*9%p for f in vec);R=at(rho);E=at(eta);I=at(iv)
            # W=67-7*8*9/8=4, P=1. The high block reconstructs U,A,c,alpha,S.
            U=4*inv(V*(8*inv(3)-30*R*E))%p;A=(2+R*U)%p;c=(5*inv(4)-5*E*inv(2))%p
            alpha=U*(5*R*inv(4)-5*inv(8)+c*inv(2))%p;S=-I*inv(32*alpha*alpha)%p
            point=[A,B,S,U,V,c,rt,alpha,j,(-1+6*rt-3*rt*rt)*inv(4)%p]
            Laurent.prime=p
            return p,rt,point
        except ValueError:continue
    raise AssertionError('No simple angular sample found in bounded prime list')


def main():
    data=residue();p,rt,point=sample(data);x=Laurent(1,1)
    base=[Laurent(a) for a in point];g,out=orig(base)
    assert all(h.lowest()>=1 for h in g) and out.lowest()==0
    g1=[h.coefficient(1) for h in g];cols=[]
    for i in range(10):
        v=base[:];v[i]+=x;pert,_=orig(v)
        cols.append([(h.coefficient(1)-d)%p for h,d in zip(pert,g1)])
    jac=nmod_mat(list(map(list,zip(*cols))),p);assert jac.rank()==10
    step=jac.solve(nmod_mat([[(-a)%p] for a in g1],p))
    lifted=[h+int(step[i,0])*x for i,h in enumerate(base)];g2,out=orig(lifted)
    assert all(h.lowest()>=2 for h in g2) and out.lowest()==0
    print(f'Native mod-{p} remainders: r={rt}, det Jacobian={jac.det()}, '
          f'all ten vanish through order one; tau^11*Y10={out.coefficient(0)} at the centre.')


if __name__=='__main__':main()
