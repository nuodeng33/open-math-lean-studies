// R12a. g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_r12a.cpp -o /tmp/check_r12a && /tmp/check_r12a
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main r12_not_called
#include "check_r12.cpp"
#undef main
#pragma GCC diagnostic pop

namespace tail {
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
bool check1(jet j,jet s,jet d,int cse){
 auto h=1-d,e=2*d-1,n=2-d;
 auto J=sq(j),S=sq(s),t=s*J,r=sq(t);
 if((t-frac(7,320)).lo()>0)return true;
 auto jd=pospow(j,d),jh=pospow(j,h),sd=pospow(s,d),p=pospow(s,h),P=sq(p),M=sq(j*jh),B=P*S*M;
 auto a=s*j,c=sd*jd,C=sq(c),u=sq(jd),H=p*j*jh;
 auto f0=C,f1=(1-M)*(1-C),E=(1-B)*(1-u),f=B+E;
 auto U=h-d*u/(1-u)+n*M/(1-M),D=1-U,A=2*U/(1-J),Z=J*A,L=1-A-Z;
 auto U0=h-d*C/(1-C)+n*B/(1-B),D0=1+U0,C0=2*U0/(1-sq(a)),A0=sq(a)*C0,L0=1-A0-C0;
 auto W=frac(8,5)*(P*C+(1-B)*(1-M)*sq((1-r)/(1-M*B))),b=M*W;
 auto gamma=P*C/W,F=f0+f1,g=(f-r*P*F)/(1-r),pr=d*f0+D0*f1,p1=d*B+D*E;
 auto q=(2*g-P*pr-p1)/sq(1-r),K=(g-p1)/(1-r),K0=K-gamma*(r+b)*q,F2=K+(r+b)*q;
 if(verbose)printf("q %.6g t %.6g M %.6g j %.6g s %.6g d %.6g\n",q.c,t.c,M.c,j.c,s.c,d.c);
 if(cse==1){
 if(q.lo()>0)return true;
 if(!(j.hi()<=.25 && (pr-F).lo()>0&&U.lo()>0))return false;
 auto rh=P*sq(sq(jh)),gu=(1-r*rh)/(1-r),qu=(2*gu-n*rh-n)/sq(1-r);
 if(qu.lo()<=0)return false;
 auto lj=hull(0,((d*(1+M)+2*cb(j)/(1-r))/(qu*sq(1-r))).hi());
 if(j.lo()>0){auto lj0=-q/(qu*j);if(lj0.rad()<lj.rad())lj=lj0;}
 auto lam=-q/qu,Kd=K+lam*(gu-n)/(1-r);
 if(!(Kd.lo()>0))return false;
 auto V=S*P*sq(jh);
 poly PH{-e*V*A*j,-e*V*L-2*A*h*lam,-e*V*A*j-2*L*h*lj+A*j*(Kd-E*(1+2*U)),(1+2*U)*Kd};
 poly Q0{1-e,e},Q1{A0,L0,C0},N0{-d*(1-e),-h*e},N1{-D0*A0,U0*(2*D0-1),U0*C0};
 poly N=f0*(N0*Q1)+f1*(N1*Q0);
 for(jet sc:{jet(2),jet(1),frac(3,2),jet(3),frac(5,2),jet(4)}){
   auto V0=shift(N,a/sc,false);
   V0[0]=-(1-e)*a*C0*pr+(N[1]+(N[2]+N[3]*a/sc)*a/sc)/sc;
   if(V0[0].lo()>=0&&V0[1].lo()>=0&&V0[2].lo()>=0&&check(PH,sc,false))return true;
 }
 return false;
}
 if(q.hi()<0)return true; // called only on q>=0
 if(!(K.lo()>=0))return false;
 auto om=pr-F+M*C*K+C*q*(b*(r-2)-1)/W;
 auto t1=h*S*M+r*om+q*C/W*(2+gamma)+n*S*M-pr+q*M*C*(2-r)+2*M*C*(f-P*F)/(1-r);
 auto t2=gamma*P*om+sq(1+gamma)*q;
 auto t3=t2+h*P*S/W;
 auto Y=pospow(a,2*d/3),mu=pospow(a,d/3),J0=H*mu;
 auto Bm=pospow(a,2-2*d/3),Rjd=pospow(j,2*d/3)*pospow(s,h-d/3);
 auto hc=pospow(s,2+h-d/3)*pospow(j,n-d/3);
 if(!(om.lo()>=0 && U.lo()>=0 && A.lo()>=0 && ((1+2*U)*F2-(1-e)*B*A).lo()>=0))return false;
 auto high1=poly{
   A*s*sq(jd)*om,
   -(1-e)*Bm*A,
   A*Rjd*t1-(1-e)*hc*L,
   2*Z*t3+(1+2*U)*K0+L*t2-(1-e)*(P*S*Z/W+B*A),
   2*D*t3*J0-2*A*jd*p*mu/W*(F2+E*D)-h*A*S*J0*P/W-(1-e)*P*S*L*J0/W,
   P*Y/W*((1+2*U)*F2-(1-e)*B*A),J0*P*Y/W*A*F2};
 poly Q0{1-e,e},Q1{A0,L0,C0},N0{-d*(1-e),-h*e},N1{-D0*A0,U0*(2*D0-1),U0*C0};
 poly N=f0*(N0*Q1)+f1*(N1*Q0),Q=Q0*Q1;
 auto T=(1+b*(2-r))*q;
 auto Uc=Bm*C0;
 auto QL=Q*poly{1,2,1};
 auto low=W*(N*poly{0,0,1})+(-C*T)*QL;
 low[0]=-T*QL[0]; low[1]=-Y*T*QL[1];
 low[2]=-W*Uc*(1-e)*pr-sq(Y)*T*QL[2];
 if((W*(pr-F)-C*T).lo()>=0)low[5]=0;
 if(verbose){
   for(auto V:{low,high1}){for(int i=0;i<=V.n;i++)printf(" %.4g",V[i].c);puts("");}
 }
 for(jet b0:{jet(1),jet(2),frac(3,2),frac(3,4),jet(3),frac(5,4),frac(1,2),jet(4),jet(6)}){
   auto low2=low;
   for(int i=4;i>=0;i--)for(int k=i;k<5;k++)low2[k]=low2[k]+(k<3?b0:Y*b0)*low2[k+1];
   if(!(low2[0].lo()>=0&&low2[1].lo()>=0&&low2[2].lo()>=0&&low2[3].lo()>=0&&low2[4].lo()>=0&&low2[5].lo()>=0))continue;
   if(verbose)printf("CUT %.4g\n",b0.c);
   bool ok=true;for(auto U1:{high1}){
      auto vv=shift(U1,inv(b0),false);
      // Last two terms nonnegative.
      if(vv[4].lo()<0){
        auto P4=2*D*t3*j*jh-2*A*jd/W*(F2+E*D)-h*A*S*j*jh*P/W-(1-e)*P*S*L*j*jh/W;
        auto P5=((1+2*U)*F2-(1-e)*B*A)/W;
        if((4*vv[3]*P5-sq(P4)).lo()>=0){vv[3]=0;vv[4]=0;}
      }
      if(A.lo()>=0 && U.lo()>=0){
       vv[6]=0;vv[5]=0;
      }
      if(!check(vv,0,false)){ok=false;break;}
   }
   if(ok)return true;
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
 jet j=frac(4,5)*b.V(0),s=fw(b.V(1)),d=b.V(2)/6+.5;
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
  printf("R%d: %s (%lld/%lld/%lld/%lld), vmax=%d nodes=%lld time=%.2f\n",reg,ok?"PASS":"FAIL",CNT[0],CNT[1],CNT[2],CNT[3],dm,visits,(clock()-a)/(double)CLOCKS_PER_SEC);fflush(stdout);
 }
 return 0;
}
}
int main(){return tail::go();}
