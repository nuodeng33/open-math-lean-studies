// MI01 R12. C++17, IEEE binary64, no fast-math or FMA contraction, assertions on.
// g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_r12.cpp -o /tmp/check_r12 && /tmp/check_r12
#ifdef NDEBUG
#error Assertions must stay enabled
#endif

#include <cmath>
#include <cfenv>
#include <ctime>
#include <limits>
#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <cstdlib>
#include <string>
#include <cassert>
#include <array>
#include <chrono>
using namespace std;
/*
Affine three-variable model of coefficients on a closed cube |u_i|≤1.
A value c+Σg_i u_i + [-r,r]. Basic rounding envelope e=2^-38.
*/
constexpr double eps=0x1p-38;
struct jet{
 double c,g[3],r;
 jet(double x=0): c(x), g{0,0,0},r(0){}
 static jet var(double x,double rad,int i){jet z=x;z.g[i]=rad;return z;}
 double grad()const{return abs(g[0])+abs(g[1])+abs(g[2]);}
 double rad()const{return r+grad();}
 double ff()const{return abs(c)+rad();}
 double hi()const{return c+rad()+eps*ff();}
 double lo()const{return c-rad()-eps*ff();}
};
jet operator+(const jet&a,const jet&b){
 jet z=a.c+b.c;for(int i=0;i<3;++i)z.g[i]=a.g[i]+b.g[i];
 z.r=a.r+b.r+eps*(a.ff()+b.ff());return z;
}
jet operator-(jet a){a.c=-a.c;for(auto &x:a.g)x=-x;return a;}
jet operator-(const jet&a,const jet&b){return a+(-b);}
jet operator*(const jet&a,const jet&b){
 jet z=a.c*b.c;for(int i=0;i<3;++i)z.g[i]=a.c*b.g[i]+a.g[i]*b.c;
 z.r=abs(a.c)*b.r+a.r*abs(b.c)+a.rad()*b.rad()+eps*a.ff()*b.ff();
 return z;
}
struct big{};
jet inv(jet a){
 if(!(a.lo()>0)) throw big{};
 jet z=1/a.c;
 for(int i=0;i<3;++i) z.g[i]=-a.g[i]*z.c*z.c;
 z.r=z.c*z.c*(a.r+a.rad()*a.rad()/a.lo())+eps*z.ff();
 return z;
}
jet operator/(const jet&a,const jet&b){return a*inv(b);}
jet sq(const jet &a){return a*a;}
jet cb(const jet &a){return a*a*a;}
jet fw(const jet &a){return sq(sq(a));}

constexpr double ln2=0x1.62e42fefa39efp-1;
double logc(double x){
 if(!(x>=0x1p-150&&x<0x1p150))throw big{};
 int n;double u=frexp(x,&n);
 if(u<.75){u*=2;n--;}
 double v=(u-1)/(u+1),y=1./43;
 if(!(abs(v)<.21)) throw big{};
 for(int i=41;i>0;i-=2)y=1./i+v*v*y;
 return n*ln2+2*v*y;
}
double expc(double x){
 if(!(abs(x)<96))throw big{};
 int n=int(x/ln2);double y=x-n*ln2,u=1;
 if(!(abs(y)<.71)) throw big{};
 for(int i=26;i>0;--i)u=1+u*y/i;
 return ldexp(u,n);
}
double trig(double x,int j){
 if(!(abs(x)<1.5))throw big{};
 double y=1;
 for(int i=28+j;i>1;i-=2)y=1-y*x*x/(i*(i-1));
 return j?x*y:y;
}
jet ln(jet a){
 if(!(a.lo()>0))throw big{};
 jet z=logc(a.c);for(int i=0;i<3;++i)z.g[i]=a.g[i]/a.c;
 z.r=a.r/a.c+.5*a.rad()*a.rad()/(a.c*a.lo())+eps*(1+z.ff());
 return z;
}
jet ex(jet a){
 if(!(a.rad()<.99))throw big{};
 jet z=expc(a.c);for(int i=0;i<3;++i)z.g[i]=z.c*a.g[i];
 z.r=z.c*(a.r+.5*a.rad()*a.rad()/(1-a.rad()/3))+eps*z.ff();
 return z;
}
jet pw(jet a,jet b){return ex(b*ln(a));}
jet twoCos(jet a){
 jet z=2*trig(a.c,0);for(int i=0;i<3;++i)z.g[i]=-2*trig(a.c,1)*a.g[i];
 z.r=2*a.r+a.rad()*a.rad()+eps*(1+z.ff());
 return z;
}
jet frac(int n,int d){return jet(n)/d;}
struct poly{
 int n;jet a[23];
 poly():n(0){}
 poly(std::initializer_list<jet> l):n(l.size()-1){copy(l.begin(),l.end(),a);}
 jet& operator[](int i){return a[i];}
 const jet& operator[](int i)const{return a[i];}
};
poly operator+(const poly&a,const poly&b){
 poly c;c.n=max(a.n,b.n);for(int i=0;i<=c.n;i++)c[i]=a[i]+b[i];
 return c;
}
poly operator*(const poly&a,const poly&b){
 poly c;c.n=a.n+b.n;assert(c.n<=22);
 for(int i=0;i<=a.n;i++)for(int j=0;j<=b.n;j++)c[i+j]=c[i+j]+a[i]*b[j];
 return c;
}
poly operator*(jet h,poly a){for(int i=0;i<=a.n;i++)a[i]=h*a[i];return a;}
struct Pair{poly num,den;};
Pair sum(Pair a,Pair b){return {a.num*b.den+b.num*a.den,a.den*b.den};}
Pair mul(jet h,Pair a){return {h*a.num,a.den};}
poly shift(poly a,jet x,bool low){
 if(low)reverse(a.a,a.a+1+a.n);
 for(int i=a.n-1;i>=0;i--)for(int j=i;j<a.n;j++)a[j]=a[j]+x*a[j+1];return a;
}
int verbose=0,badcol=0;
bool pos(double *a,int n,int depth){
 if(!(a[0]>=0&&a[n]>=0))return false;
 bool ok=true;for(int i=1;i<n;i++)if(!(a[i]>=0))ok=false;
 if(ok)return true;
 if(depth==0)return false;
 double u[23],v[23],l[23];l[0]=a[0];
 for(int i=0;i<=n;i++)u[i]=a[i];
 v[n]=a[n];
 for(int j=n;j>=1;j--){
  for(int i=0;i<j;i++)u[i]=.5*(u[i]+u[i+1])-eps*(abs(u[i])+abs(u[i+1]));
  v[j-1]=u[j-1];l[n-j+1]=u[0];
 }
 return pos(v,n,depth-1) && pos(l,n,depth-1);
}
bool check(poly a,jet x,bool low){
 a=shift(a,x,low);
 if(verbose>1){for(int i=0;i<=a.n;i++) printf(" %.2g(%0.1g)",a[i].c,a[i].r); puts("");}
 bool ok=true;
 for(int i=0;i<=a.n;i++) if(!isfinite(a[i].ff()))throw big{};
 for(int i=0;i<=a.n;i++)if(!(a[i].lo()>=0)){ok=false;badcol=i;}
 if(ok)return true; double u[23];
 for(int i=0,C=1;i<=a.n;i++,C=C*(a.n-i+1)/i)u[i]=(a[i].lo()-eps*a[i].ff())/C;
 return pos(u,a.n,10);
}


const poly ONE2{1,2,1};
struct datum{jet f,p;Pair rem;};
datum operator+(const datum&a,const datum&b){return {a.f+b.f,a.p+b.p,sum(a.rem,b.rem)};}
struct val{
 datum lo,hi;jet q,k,t,r,b;
 val(datum u,datum v,jet T,jet B):lo(u),hi(v),t(T),r(sq(t)),b(B){
  jet g=(hi.f-r*lo.f)/(1-r);
  k=(g-hi.p)/(1-r);
  q=(2*g-lo.p-hi.p)/sq(1-r);
 }
 Pair curv(bool low)const{
   const datum &a=low?lo:hi;
   return {a.rem.num+(low?r*k:k)*(a.rem.den*ONE2),a.rem.den};
 }
 Pair shiftq(bool low)const{
   Pair f=curv(low);
   poly P=low?poly{r*q*((r+b)*b-sq(1+b)),0,sq(r)*q*(r+b)}:poly{-r*q*(r+b),0,q*(r+b)};
   f.num=f.num*poly{b,0,low?r:1}+(P*ONE2)*f.den;
   return f;
 }
};
struct Cell {
 jet d,e,n,m,k,t,r,w,b,j,a,J,R,M,B,L,y,RL,rho,AA,BB,tc;
 Cell(jet T,jet W,jet D,jet ratio,jet shift=frac(5,8)){
  t=T;w=W;d=D;e=2*d-1;n=2-d;m=2+d;k=2*m;
  r=sq(t);b=(r+w*(1-w)*sq(1-r))/shift;
  M=w+(1-w)*pw(t,2*n);j=pw(M,inv(2*n));a=t/j;J=sq(j);R=sq(a);B=pw(t,2*n)/M;
  tc=ratio;
 }
 void initF(){
  jet k1=pw(t,k),kc=pw(tc,k);
  RL=(k1*(1-kc)+w*(1-k1))/(1-kc+w*kc*(1-k1));
  L=pw(RL,inv(k)); y=tc*t;
  rho=(pw(tc,-2*d)-fw(tc))*(1-kc*k1)/((1-RL)*(1-k1/RL));
  jet cc=twoCos((frac(314159265,100000000)+frac(35897932,100000000)/1e8)/m);
  AA=2-sq(cc)-cc;BB=2-2*cc+cb(cc);
 }
 datum Zpart(bool low){
  jet h=n-1;
  jet v=low?a:j;
  jet vv=sq(v),vd=pw(v,2*d),vn=low?B:M;
  jet W=h-d*vd/(1-vd)+n*vn/(1-vn);
  jet D=low?1+W:1-W;
  jet arc=2*W/(1-vv);
  jet A=low?vv*arc:arc, C=low?arc:vv*arc;
  jet f0=low?vd:B,f1=low?(1-M)*(1-vd):(1-B)*(1-vd);
  jet fac=low?pw(a/j,2*h):jet(1);
  Pair P0{{(d-1)*e,-d*(1-e)},{e,1-e}};
  Pair P1{{(D-1)*C,(D-1)*(2*D-1),-D*A},{C,1-A-C,A}};
  return {fac*(f0+f1),fac*(d*f0+D*f1),mul(fac,sum(mul(f0,P0),mul(f1,P1)))};
 }
 datum Fpart(bool low,bool main){
  bool rev=low&&main;
  jet v=low?(main?t/L:tc):(main?L:y);
  jet vd=pw(v,2*d),vk=pw(v,k);
  jet g=d*vd/(1-vd)-m*vk/(1-vk);
  jet D=rev?2-g:g;
  jet fac=(1-vd)/(1-vk);
  if(low||!main)fac=fac*sq(t/sq(L));
  if(!main){fac=fac*rho;if(!low)fac=fac*r;}
  jet C0=1,C1=AA*v,C2=BB*sq(v),C3=AA*cb(v),C4=fw(v);
  if(!rev){swap(C0,C4);swap(C1,C3);}
  jet ap=(C1+2*C2+3*C3+4*C4-(4-2*D)*(C0+C1+C2+C3+C4))/(1-sq(v));if(rev)ap=-ap*sq(v);
  Pair P{{(D-1)*C0,(D-1)*(C1+2*C0),(D-1)*(C2+2*C1+3*C0)-D*C0,ap-D*(C3+2*C4),-D*C4},
           {C0,C1,C2,C3,C4}};
  return {fac,D*fac,mul(fac,P)};
 }
};
int test(Cell &c){
 auto t=c.t,b=c.b;
 val Z(c.Zpart(true),c.Zpart(false),t,b);
 bool z=(Z.q.hi()>=0);
 if(verbose)printf("Z %.10g (%.3g), t=%.8g w=%.8g d=%.8g b=%.8g\n",Z.q.c,Z.q.rad(),t.c,c.w.c,c.d.c,b.c);
 jet cut=pw(t,.5);
 for(bool low:{true,false})if(z||verbose) {
   auto J=Z.shiftq(low);
   if(low&&J.num[0].lo()<0&&(b*(Z.lo.p-Z.lo.f+c.r*Z.k)+c.r*Z.q*(b*(c.r-2)-1)).lo()>=0)J.num[0]=0;
   if(!check(J.num,cut,low))z=false;
  }
 if(z&&Z.q.lo()>=0)return 1;
 c.initF();val F(c.Fpart(true,true)+c.Fpart(true,false),c.Fpart(false,true)+c.Fpart(false,false),t,b);
 if(verbose)printf("F %.10g (%.3g) L=%.8g\n",F.q.c,F.q.rad(),c.L.c);
 if(F.q.lo()<=0&&!verbose)return -1;
 bool f=true;for(bool low:{true,false}) if(!check(F.shiftq(low).num,cut,low))f=false;
 if(f&&F.q.lo()>0)return 2;
 bool a=(z||Z.q.hi()<=0)&&F.q.lo()>0;
 cut=c.L*frac(3,5);
 for(bool low:{true,false}){
   auto J=sum(mul(F.q,Z.curv(low)),mul(-Z.q,F.curv(low)));
   if(low && J.num[0].lo()<0&&(F.q*(Z.lo.p-Z.lo.f+c.r*Z.k)-Z.q*(F.lo.p-F.lo.f+c.r*F.k)).lo()>=0)J.num[0]=0;
   if(!check(J.num,low?t/cut:cut,low))a=false;
 }
 if(a)return 3;
 return -2;
}


long long CNT[10],visits;int dm;
struct box{
 double lo[3]={0},hi[3]={1,1,1};
 jet V(int i)const{return jet::var(.5*(lo[i]+hi[i]),.5*(hi[i]-lo[i]),i);}
};

int reg=0;
bool verify(const box &b,int depth){
 dm=max(dm,depth);
 jet t=b.V(0),w=b.V(1),d=b.V(2)/6+.5;
 jet cap=frac(5,8);
 if(reg==0){t=frac(7,40)*t;w=.5*w;}
 if(reg==1){t=frac(7,40)+frac(3,200)*t;w=frac(3,10)*w;}
 if(reg==2){t=frac(19,100)+t/100;w=frac(1,20)+frac(13,100)*w;cap=frac(56,100);}
 if(reg==3){t=frac(1,5)+t/100;w=frac(1,20)+frac(13,100)*w;cap=frac(563,1000);}
 int ans=-1;visits++;
 double sc[3]={t.rad()/t.c,.6*w.rad()/(w.c+t.c*t.c*t.c*.25),8*d.rad()};
 try{
  if(reg<2 && (w-frac(6,5)*pw(t,2+d)).hi()<0){CNT[0]++;return true;}
  Cell c(t,w,d,frac(4,5),cap);
  ans=test(c);
  if(ans>0){CNT[ans]++;return true;}
 }catch(big&){ans=-3;}
 if(depth>67){
  printf("FAIL t %.16g(%.2g) w %.16g(%.2g) d %.16g(%.2g) ans %d\n",t.c,t.rad(),w.c,w.rad(),d.c,d.rad(),ans);
  verbose=2;
  try{Cell c(t,w,d,frac(4,5),cap);test(c);}catch(big&){}
  return false;
 }
 int i=max_element(sc,sc+3)-sc;assert(b.hi[i]-b.lo[i]>=0x1p-48);
 box b1=b,b2=b;b1.hi[i]=b2.lo[i]=.5*(b.lo[i]+b.hi[i]);
 return verify(b1,depth+1)&&verify(b2,depth+1);
}
int main(){
 static_assert(numeric_limits<double>::is_iec559&&numeric_limits<double>::digits==53);
 assert(fegetround()==FE_TONEAREST);
 double LT=1./8;
 for(reg=0;reg<4;++reg){
  box z; if(reg==0)z.lo[0]=LT;
  dm=0;visits=0;for(auto &a:CNT)a=0;
  auto a=clock();
  feclearexcept(FE_ALL_EXCEPT);
  bool ok=verify(z,0); if(!ok)return 1;
  assert(!fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
  printf("R%d: %s (%lld/%lld/%lld/%lld), vmax=%d nodes=%lld time=%.2f\n",reg,ok?"PASS":"FAIL",CNT[0],CNT[1],CNT[2],CNT[3],dm,visits,(clock()-a)/(double)CLOCKS_PER_SEC);fflush(stdout);
 }
}
