// MI-01 R18b. See R12 arithmetic contract. C++17, no fast-math or FMA.
// g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_r18b.cpp -o /tmp/check_r18b && /tmp/check_r18b
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main r12_unused
#include "check_r12.cpp"
#undef main
#pragma GCC diagnostic pop

namespace lp {
int n,m,A;
int maxD;long long calls,leaves,skips;
void fix(int N){n=N;m=n/2;A=m-1;}
jet pn(jet x,int p){jet y=1;for(int i=0;i<p;i++)y=y*x;return y;}
jet clip(jet x,double a=0,double b=1){
 double l=max(a,x.lo()),h=min(b,x.hi());assert(h>=l);
 if(l==x.lo()&&h==x.hi())return x;
 jet z=(l+h)*.5;z.r=.5*(h-l)+eps*(abs(l)+abs(h));return z;
}
jet Bfun(jet u){
 // B(u)=sum (-u)^i/(i+2)! at 0<=u<=3, through i=28.
 jet z=1;for(int i=30;i>2;i--)z=1-u*z/i;
 z=z*.5; z.r+=1.e-14;return z;
}
struct Pad{
 jet val,der;Pair F;
 Pad(jet j,jet e,jet uj, bool rev=false){
  jet f,c,je=ex(-e*uj),z=1-j,s=1+e,k=n-s,J=pn(j,n-2)*ex(-(1-e)*uj);
  if(uj.hi()<1){
    jet x=Bfun(uj),y=Bfun(e*uj),a=1-uj*x,b=1-e*uj*y;
    f=a/b;c=(x-e*y)/(a*b);
  }else {
    f=(e*uj).hi()<1?z/(uj*(1-e*uj*Bfun(e*uj))):e*z/(1-je);c=(1-f)/z;
  }
  c=clip(c);f=clip(f);
  jet b;
  if(uj.hi()<1){
    b=clip((1-e)*(1-(1-e)*uj*Bfun((1-e)*uj))/(1-uj*Bfun(uj))-c);
  }else b=clip((1-ex(-(1-e)*uj))/z-c);
  poly P,Q;Q.n=n-1;P.n=n;
  Q[n-1]=c;Q[0]=pn(j,n-2)*b;
  Q[n-2]=f;for(int i=n-3;i>0;i--)Q[i]=Q[i+1]*j;
  jet n0=je*(1-c),n1=e/f+je*c;
  if(rev){swap(n0,n1);reverse(Q.a,Q.a+n);}
  P[n-1]=n0;P[n]=n1;F={P,Q};
  if(uj.lo()>.38){
    val=(1-j*je)/(1-J);
    der=(s-k*J*val)/(1-J);
    if(rev)der=n*val-der;
  }else{
    jet x=s*uj,y=k*uj;if(y.hi()>3)throw big{};jet B=Bfun(x),C=Bfun(y),f=1-x*B,g=1-y*C;
    val=s*f/(k*g);der=(k+s*B/f-k*C/g)*val;if(rev)der=n*val-der;
  }
 }
};
poly quot(poly x,bool low){
 poly q;q.n=x.n-2;int sp=low?A+3:2*n-1;
 for(int i=0;i<=sp;i++){
   jet s=0;for(int j=0;j<=i;j++)s=s+(i-j+1)*x[j];q[i]=s;
 }
 for(int i=q.n;i>sp;i--){
   jet s=0;for(int j=i+2;j<=x.n;j++)s=s+(j-i-1)*x[j];q[i]=s;
 }
 for(int i=0;i<=q.n;i++) if((i<A||i>2*n+A-2)&&q[i].lo()<0)q[i]=0;
 return q;
}
bool skip(jet x,jet sig,jet w){
 jet s=6*sig/n, q=6/s, K=q-1;
 x=-x*frac(n,6);
 jet t=ex(x), h=ex((3-s)*x);
 jet A=3*(2-s)-3*(4-s)*t+h*((6-s)*(1+t)-4*(3-s)*cb(t)+2*(3-s)*fw(t));
 jet D=(3-s)*(1-h)*(s*(1-h*cb(t))-(6-s)*(h-cb(t)));
 if(D.lo()<=0)throw big{};
 jet X=(1-t)*A/D;
 if((2*t-5*X).lo()>0)return true;
 jet r=ex(s*x),K1=cb(t)*h,T=sq(cb(t)),V=ex((2-s)*x);
 jet L=K*(1+T)-2*r*(1-K1)/(1-r);
 jet dL=q*K*K1-2*(1-q*K1+K*T)/sq(1-r);
 jet U=(1-r)*(1-K1),dU=-1-K*sq(h)+q*K1;
 jet G=(1-sq(t))*(1-fw(t)),dG=-(q/3)*V*(1+2*sq(t)-3*fw(t));
 jet R=(L*dG-dL*G)/(dL*U-L*dU);
 jet g=(q-3)/(q-2);
 return ((R+X*V/g)*w-(1-w)*ex((5-s)*x)*(X-R*t)).lo()>0;
}
int test(jet g,jet u,jet z){
 jet e=n==8?.5+u/2:u/8,s=1+e,k=n-s, rho=(k-A)/(k-s);
 jet lc=z/(n==8?7:3),c=ex(-lc),ck=ex(-k*lc);
 jet B=frac(6,5),logB=ln(B);
 jet logt=g*ln(2),logl=rho*logt-logB/k,logv=(A-s)*logt/(k-s)+logB/k;
 jet t=ex(-logt),l=ex(-logl),v=ex(-logv),j=c*t;
 jet T=ex(-logt*k),L=ex(-logl*k),V=ex(-logv*k);
 jet w=(1-ck)*(L-T)/((1-T)*(1-L*ck));
 if(g.c<1.8){try{if(skip(logt,s,w)){++skips;return 0;}}catch(big&){}}
 jet om=(1-T*ck)*(1-ck)/((1-L)*(1-V));
 jet eta=V*om, phi=ex(-(A-s)*s*logt/(k-s))*om/B, rev=ex(logB*(s/k-1));
 Pad P(l,e,logl),Q(j,e,logt+lc),R(v,e,logv,true),S(c,e,lc);
 jet f1=P.val+eta*Q.val, p1=P.der+eta*Q.der, f0=rev*R.val+phi*S.val, p0=rev*R.der+phi*S.der;
 jet ts=pn(t,A),tm=ts*t,aa=1-w*(1-ts),bb=1-w*(1-tm*t);
 jet hp=A*bb+(A+2)*aa;
 jet H=cb(1-t)*(m==3?2*(1+t):3+4*t+3*sq(t))*(bb-t*aa);
 jet la=((1-tm)*(t*p1+p0)-n*t*(f1-ts*f0))/H;
 jet delta=w*ts*(1-sq(t)),I0=(1-t)*(bb-t*aa);
 jet d=(la*hp-p1)/m, be=(f1-ts*f0-p1*(1-tm)/m+la*(delta*(1-tm)/m+ts*I0))/sq(1-tm);
 jet al=d-2*be,E=la*(I0-t*delta/m)-f0+(p1/m+(2-tm)*be)*t;

 if(min({al.lo(),E.lo(),be.lo(),la.lo()})<=0)return 1;
 poly a,b;a.n=b.n=n;
 a[0]=E*ts;a[A]=-la*bb;a[m]=al;a[m+1]=-la*aa;a[n]=be;
 b[0]=E;b[A]=-la*bb;b[m]=al*t;b[m+1]=-la*aa*sq(t);b[n]=be*tm*t;
 Pair hi=sum(P.F,mul(eta,Q.F)),lo=sum(mul(rev,R.F),mul(phi,S.F));
 poly U=quot(hi.num+a*hi.den,false),W=quot(lo.num+b*lo.den,true);
 jet cut=frac(27,25);
 if(!check(U,l*cut,false))return 2;
 if(!check(W,v/cut,true))return 3;
 return 0;
}
int mx=70;
bool rec(box b,int dep){
 ++calls;maxD=max(maxD,dep);
 jet x=b.V(0),y=b.V(1),z=b.V(2);
 int ans=4;
 try{ans=test(x,y,z);}catch(big&){}
 if(ans==0){++leaves;return true;}
 if(dep>=mx||calls>5000000){
   printf("FAIL %d %.12g %.12g %.12g d%d cnt%lld\n",ans,x.c,y.c,z.c,dep,calls);
   return false;
 }
 double f[3]={x.rad(),y.rad()*(n==8?.37:.14),z.rad()*(n==8?.28:.48)};
 int i=max_element(f,f+3)-f;
 box u=b;b.hi[i]=u.lo[i]=.5*(b.hi[i]+b.lo[i]);
 return rec(b,dep+1)&&rec(u,dep+1);
}
int run(){
 static_assert(numeric_limits<double>::is_iec559&&numeric_limits<double>::digits==53);
 assert(fegetround()==FE_TONEAREST);
 for(int N:{6,8}){
  fix(N);
  box b;b.lo[0]=n==6?1:.75;b.hi[0]=16;
  maxD=0;calls=leaves=skips=0;feclearexcept(FE_ALL_EXCEPT);
  bool ok=rec(b,0);
  if(!ok)return 1;
  assert(!fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
  printf("R18b %d: %lld leaves, including %lld skips, depth %d PASS\n",n,leaves,skips,maxD);
 }
 return 0;
}
}
int main(){return lp::run();}
