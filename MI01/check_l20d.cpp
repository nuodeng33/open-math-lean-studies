// L20d. g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_l20d.cpp -o /tmp/check_l20d && /tmp/check_l20d
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main r12_not_called
#include "check_r12.cpp"
#undef main
#pragma GCC diagnostic pop

namespace l20d {
jet hull(double a,double b){
 if(!(a<=b))throw big{};
 jet x=.5*(a+b);x.r=.5*(b-a)+eps*(abs(a)+abs(b));
 return x;
}
jet pospow(jet x,jet d){ // 0<x<=1
 if(!(d.lo()>0)) throw big{};
 if(x.lo()>0&&x.rad()<x.c*.2){try{return pw(x,d);}catch(big&){}}
 double s=x.lo(),t=min(1.,x.hi());
 if(!(t>0))throw big{};
 jet y=t==1.?jet(1):pw(t,d.lo());
 double l=0;
 if(s>0x1p-40)l=pw(s,d.hi()).lo();
 return hull(l,y.hi());
}

struct JetQ{
 jet M,N,O,z,U,A,B;poly Q,R;
 JetQ(jet y,jet V,jet cc) : z(sq(y)),U(V){
    A=inv(1+z-cc*y);B=2*U/(1-z)-A;
    M=A*B;N=A+B-2*M*(1+z);O=2*M*z-cc*y*A*(1-B*(1+z));
    Q={M*sq(z),N*z,O,N,M};
    R={-(1+U)*Q[0],-(1+U)*(2*Q[0]+Q[1]),(2*U-1)*M+U*(2*N+O),U*(N+2*M),U*M};
 }
 poly p(jet E,jet F){
   poly L=E*R+(-F)*Q;
   L[0]=-(E*(1+U)+F)*M*z;
   L[1]=-(E*(1+U)*(2*M*z+N)+F*N);
   return L;
 }
};
// Q_y and R_y above use coefficients in ascending order.
// p returns the constant coefficient divided by y^2 and
// the linear coefficient divided by y^2; the caller adjusts.
bool check1(jet j,jet s,jet d,int cse){
 auto h=1-d,n=2-d;
 auto J=sq(j),S=sq(s),t=s*J,r=sq(t);
 if((t-frac(7,320)).lo()>0)return true;
 auto jd=pospow(j,d),jh=pospow(j,h),sd=pospow(s,d),p=pospow(s,h),P=sq(p),M=sq(j*jh),B=P*S*M;
 auto a=s*j,c=sd*jd,C=sq(c),u=sq(jd),H=p*j*jh;
 auto f0=C,f1=(1-M)*(1-C),E=(1-B)*(1-u),f=B+E;
 auto U=h-d*u/(1-u)+n*M/(1-M),D=1-U;
 auto U0=h-d*C/(1-C)+n*B/(1-B),D0=1+U0;
 auto W=frac(20,13)*(P*C+(1-B)*(1-M)*sq((1-r)/(1-M*B))),b=M*W;
 auto gamma=P*C/W,F=f0+f1,g=(f-r*P*F)/(1-r),pr=d*f0+D0*f1,p1=d*B+D*E;
 auto q=(2*g-P*pr-p1)/sq(1-r),K=(g-p1)/(1-r);
 jet cc=-twoCos((frac(314159265,100000000)+frac(35897932,100000000)/1e8)*(1-inv(n)));
 JetQ W1(j,U,cc),W0(a,U0,cc);
 if(verbose)printf("q %.6g t %.6g M %.6g j %.6g s %.6g d %.6g K %.8g pr-F %.7g\n",q.c,t.c,M.c,j.c,s.c,d.c,K.c,(pr-F).c);
 if(cse==1){
   if(q.lo()>0)return true;
   auto rh=P*sq(sq(jh)),gu=(1-r*rh)/(1-r),qu=(2*gu-n*rh-n)/sq(1-r);
   auto lam=-q/qu,Kd=K+lam*(gu-n)/(1-r);
   if(!(Kd.lo()>0 && (pr-F).lo()>0 && (E*U-lam*h).lo()>0))return false;
   auto low=W0.p(f1,C*h),high=W1.p(E,lam*h);
   low[1]=a*low[1]; high[1]=j*high[1];
   low[3]=a*low[3];high[3]=j*high[3];
   low[4]=0;high[4]=0;
   if(low[3].lo()<0||high[3].lo()<0) {
    if(!((f1*U0-C*h).lo()>=0))return false;
    low[3]=high[3]=0;
   }
   for(auto l:{jet(1),frac(1,2),frac(3,2),jet(2),frac(3,4),jet(3),frac(1,4)}) if(check(low,l,false)&&check(high,inv(l),false))return true;
   return false;
 }
 if(q.hi()<0)return true;
 auto om=pr-F+M*C*K+C*q*(b*(r-2)-1)/W;
 if(verbose)printf("om %.8g U %.8g C %.8g\n",om.c,U.c,C.c);
 if(om.lo()<0||K.lo()<0)return false;
 auto beta=n*S*M-pr+2*M*C*((f-P*F)/(1-r)+(1-r/2)*q)+(2+gamma)*C*q/W;
 const auto &l=W0;const auto &k=W1;
 poly N=f1*l.R+(-h*C)*l.Q;
 jet T=(1+b*(2-r))*q;
 poly tar=ONE2*l.Q;
 poly low=W*(poly{0,0,1}*N)+(-C*T)*tar;
 auto ja=pospow(a,n),ja2=sq(ja);
 low[0]=-T*l.M*ja2;
 low[1]=-T*(l.N+2*l.M*sq(a))*ja;
 low[2]=-W*(f1*(1+U0)+h*C)*l.M*ja2-T*tar[2];
 low[3]=-W*ja*(f1*(1+U0)*(l.N+2*l.M*sq(a))+h*C*l.N)-c*T*tar[3];
 if((W*(pr-F)-C*T).lo()>=0)low[6]=low[5]=0;
 poly Q{k.M*u,k.N*p*jd,k.O*P,k.N*P*H,k.M*P*sq(H)};
 poly Bmat{k.R[2]+(1+U)*(k.Q[2]+2*k.Q[1]+k.Q[0]),H*(k.R[3]+(1+U)*(k.Q[3]+2*k.Q[2]+k.Q[1])),sq(H)*(k.R[4]+(1+U)*(k.Q[4]+2*k.Q[3]+k.Q[2]))};
 poly Cmat{-(1+U)*k.M*u,-(1+U)*(k.N+2*k.M*J)*p*jd,P*k.R[2]};
 poly high=E*(poly{0,0,1}*(Bmat+inv(W)*Cmat))+beta*(Q*poly{1,2*H,sq(H)});

 high[6]=high[5]=0;
 auto h3=j*jh*(E*k.R[3]+sq(1+gamma)*q*(k.N+2*k.O+k.Q[1]))-E/W*(1+U)*(k.N+2*k.M*J)*jd;
 auto h4=M*(E*k.R[4]+sq(1+gamma)*q*(k.M+2*k.N+k.O))+E/W*k.R[2];
 if(h4.lo()>0){
   if(h3.lo()>=0)high[3]=high[4]=0;
   else if((P.hi()<.1||j.hi()<.15)&&P.lo()<.03) {
      high[2]=high[2]-sq(jet(h3.lo()))/(4*h4); high[3]=high[4]=0;
   }
 }
 if(verbose)for(auto vv:{low,high}){for(int i=0;i<=vv.n;i++)printf(" %.5g",vv[i].c);puts("");}
 for(auto l0:{jet(1),frac(1,2),frac(3,2),jet(2),frac(3,4),jet(3),frac(1,4),frac(2,5),frac(5,4),frac(1,3),frac(1,5),frac(3,5),frac(5,8)}){
  auto vv=low;
  for(int i=5;i>=0;i--)for(int k=i;k<6;k++)vv[k]=vv[k]+(k<4?l0:l0*c)*vv[k+1];
  bool good=true;for(int i=0;i<=vv.n;i++)if(!(vv[i].lo()>=0))good=false;
  if(good&&check(high,inv(l0),false))return true;
 }
 return false;
}
long long CNT[10],visits;int dm;
struct box{
 double lo[3]={0},hi[3]={1,1,1};
 jet V(int i)const{return jet::var(.5*(lo[i]+hi[i]),.5*(hi[i]-lo[i]),i);}
};

int reg=0;
bool verify(const box &b,int depth){
 dm=max(dm,depth);
 jet j=frac(82,100)*b.V(0),s=fw(b.V(1)),d=(2+b.V(2))/6;
 visits++;
 double sc[3]={j.rad()*2, .9*b.V(1).rad(),5*d.rad()};
 try{
  if(check1(j,s,d,reg)){CNT[1]++;return true;}
 }catch(big&){}
 if(depth>60){
  printf("FAIL j %.16g(%.2g) s %.16g(%.2g) d %.16g(%.2g)\n",j.c,j.rad(),s.c,s.rad(),d.c,d.rad());
  verbose=2;
  try{check1(j.c,s.c,d.c,reg);}catch(big&){puts("overflow");}
  return false;
 }
 int i=max_element(sc,sc+3)-sc;assert(b.hi[i]-b.lo[i]>=0x1p-48);
 box b1=b,b2=b;b1.hi[i]=b2.lo[i]=.5*(b.lo[i]+b.hi[i]);
 return verify(b1,depth+1)&&verify(b2,depth+1);
}
int go(){
 static_assert(numeric_limits<double>::is_iec559&&numeric_limits<double>::digits==53);
 assert(fegetround()==FE_TONEAREST);
 for(reg=0;reg<2;reg++){
  box z;
  dm=0;visits=0;for(auto &a:CNT)a=0;
  auto a=clock();
  feclearexcept(FE_ALL_EXCEPT);
  bool ok=verify(z,0);if(!ok)return 1;
  assert(!fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
  printf("D%d: %s (%lld/%lld/%lld/%lld), vmax=%d nodes=%lld time=%.2f\n",reg,ok?"PASS":"FAIL",CNT[0],CNT[1],CNT[2],CNT[3],dm,visits,(clock()-a)/(double)CLOCKS_PER_SEC);fflush(stdout);
 }
 return 0;
}
}
int main(){return l20d::go();}
