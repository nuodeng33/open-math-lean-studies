"""Two actual angular equations for the tilted (h,q)-unit cubic place."""
from flint import fmpq_mpoly_ctx,fmpq,nmod_mpoly_ctx,nmod_poly
def inputs(full):
 R=fmpq_mpoly_ctx.get(('A','p','nu',*(f'P{i}' for i in range(2,14)))) if full else fmpq_mpoly_ctx.get(('A','p'))
 one,zero=R.constant(1),R.constant(0)
 if full:
  A,p,nu,*yy=R.gens()
 else:
  A,p=R.gens();nu=one
  yy=list(map(R.constant,[3,5,-2,7,11,-1,13,17,-3,19,-7,23]))
 Y=[one,zero,*yy];B=-nu*A
 P,Q=Y[2]/8,Y[3]/8
 chi=(Y[5]-56*P*Q)/3+5*(A-2*P)*(B-2*Q)/2+P*B+Q*A-2*P*Q
 k=(Y[2]-3*A)/2;l=(Y[3]-3*B)/2;h=chi-A*l-B*k+2*k*l
 C=[one,zero,A,B,zero,chi,zero,zero]+[zero]*6
 def div(F,G):
  q=[one]
  for n in range(1,14):q.append(F[n]-sum((q[n-j]*G[j] for j in range(1,n+1)),zero))
  return q
 def coeffs():
  r=div(Y,C);W=[one]
  for n in range(1,14):W.append((r[n]-sum((W[j]*W[n-j] for j in range(1,n)),zero))/2)
  return W,div(W,C)
 W,tau=coeffs();C[6]=2*tau[6]/3
 W,tau=coeffs();C[7]=2*tau[7]/3
 W,tau=coeffs()
 n=tau[9];ww=W[13]
 u0=-A*A+nu*B;C_s=B-l+nu*(A-k);Cst=C[7]+nu*C[6]-A*chi-C_s*u0
 K6,K5,K3=2*k-A,2*l-B,2*k*l-chi
 barD=K5-nu*K6;G=K5+nu*K6;H=chi+2*nu*A*A+nu**3*A
 Tnum=3*(barD*Cst-H*(K3-C_s*K6+3*G*p+6*nu*p*p))
 Tden=4*nu*barD
 # s = -2(n+GT)/(3h), q=-2nu H p鲁/(h D), d=H p鲁/D.
 P1=(-2*p*(n*Tden+G*Tnum)*barD+12*nu*H*p**4*Tden
       +3*h*p*u0*Tden*barD-3*h*Tnum*barD-3*h*H*p*(K6+3*p)*Tden)
 P1=P1//barD
 P2=(6*h*ww+n*n)*Tden**2+192*nu**4*H**2*p**6-(G**2-2*nu*h)*Tnum**2
 return R,(P1,P2),(h,barD,H,Tnum,n,ww)

def sylvester_bounds(left,right):
    reachable={0:(0,0)}
    for i in range(10):
        levels={}
        for mask,(lo,hi) in reachable.items():
            for j in range(10):
                degree=j-i if i<6 else j-i+6
                items=left if i<6 else right
                if mask & (1<<j) or not 0<=degree<len(items) or items[degree] is None:
                    continue
                lower,upper=items[degree]
                nxt=mask|(1<<j)
                old=levels.get(nxt,(1000,-1000))
                levels[nxt]=(min(old[0],lo+lower),max(old[1],hi+upper))
        reachable=levels
    return reachable[(1<<10)-1]


def native_check():
 from flint import fmpq_poly as P
 from math import comb,factorial
 R,(f,g),(h,D,H,Tnum,n,_) = inputs(True);A,p,nu=fmpq(2),fmpq(1),fmpq(1)
 vals=[3,5,-2,7,11,-1,13,17,-3,19,-7,23]
 data={i:fmpq(v) for i,v in enumerate([A,p,nu,*vals]) if i not in (10,14)}
 def ev(z):return z.subs(data).leading_coefficient()
 for eq,slot in ((f,10),(g,14)):
  z=eq.subs(data);data[slot]=-z.subs({slot:0}).leading_coefficient()/z.derivative(slot).leading_coefficient()
 assert not f.subs(data) and not g.subs(data)
 A=ev(R.gen(0));nu=ev(R.gen(2));B=-nu*A
 hh,D0,H0,T,n0=map(ev,(h,D,H,Tnum,n))
 T/=4*nu*D0
 G=data[4]+nu*data[3];s=-2*(n0+G*T)/(3*hh);q=-2*nu*H0*p**3/(D0*hh);alpha=1/p;lam=-nu/(q*hh)
 ys=[fmpq(1),fmpq(0)]+[data[i] for i in range(3,15)]+[fmpq(0)]*19
 Y=P(ys[::-1]);k=(ys[2]-3*A)/2;l=(ys[3]-3*B)/2;chi=hh+A*l+B*k-2*k*l
 C=P([0,0,0,chi,s,B,A,0,1])
 def series_div(a,b):
  r=[]
  for i in range(len(a)):r.append(a[i]-sum(r[j]*b[i-j] for j in range(max(0,i-len(b)+1),i)))
  return r
 def series():
  Cr=list(C.coeffs())[::-1];ratio=series_div(ys,Cr);W=[fmpq(1)]
  for i in range(1,len(ratio)):W.append((ratio[i]-sum(W[j]*W[i-j] for j in range(1,i)))/2)
  Tr=series_div(W,Cr)
  return W,Tr
 W,tau=series();C[2]=2*(tau[6]-T)/3;W,tau=series();C[1]=2*(tau[7]-nu*T)/3;W,tau=series()
 assert tau[6]==T and tau[7]==nu*T and 2*W[13]+q*q*hh==0
 Cr=P(C.coeffs()[::-1]);Hr=series_div([(Cr*Cr)[j] for j in range(33)],W)
 Dstar=P(W[:13][::-1])+q*C+q*q*P(Hr[:5][::-1])/2
 V,J=divmod(Y//Dstar,Dstar);M,L=divmod(Dstar,V)
 def r(i,y):
  X=P([0,nu,1]);d=Dstar+y*alpha*M+y*X+lam*y*y
  rem=Y%d
  return rem[i]-(V[i]*rem[8] if i in (6,5,3) else 0)
 def coeff(j,power):
  return sum((-1)**(power-i)*comb(power,i)*r(j,fmpq(i)) for i in range(power+1))/factorial(power)
 assert [coeff(i,3) for i in (6,5,3,7)]==[0]*4
 assert coeff(10,3)==2*lam and coeff(9,3)==nu*2*lam
 assert coeff(11,2)==0 and coeff(11,3)==0
 assert (hh,q,T,lam)==(fmpq(-128,3),fmpq(-13,2304),fmpq(359,108),fmpq(-54,13))


def verify():
    native_check()
    R,forms,(h,D,H,T,_,_)=inputs(True)
    def bounds(f):
        answer=[]
        for j in range(int(f.degrees()[1])+1):
            z=R.from_dict({(m[0],0,*m[2:]):v for m,v in f.to_dict().items() if m[1]==j})
            if not z:
                answer.append(None)
                continue
            degree=int(z.degrees()[0]);order=0
            while not z%H:
                z//=H
                order+=1
            answer.append((order,degree))
        return answer
    ls=[bounds(f) for f in forms]
    assert sylvester_bounds(*ls)==(6,52)
    R,(F,G),(h,D,H,T,_,_)=inputs(False)
    projection=F.resultant(G,1)
    assert projection.degrees()[0]==52 and not projection%(H**6)
    legal=projection//(H**6)
    assert legal.degrees()[0]==40 and legal.gcd(legal.derivative(0)).is_constant()
    for guard in (D*h*H,F.subs({1:0}),F.resultant(T,1)):
        assert legal.gcd(guard).is_constant()
    assert R.from_dict({(m[0],0):v for m,v in F.to_dict().items() if m[1]==4}).gcd(legal).is_constant()
    print("Sylvester upper degree 52, sixth power of a quadratic base factor, 40 simple legal cubic centers.")


if __name__=="__main__":
    verify()
