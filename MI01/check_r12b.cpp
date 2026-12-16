// R12b. g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_r12b.cpp -o /tmp/check_r12b && /tmp/check_r12b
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

struct FD{
  jet H,D;
  FD(jet i,jet d,jet m){
    auto u=pospow(i,2*d),v=u*fw(i);
    H=(1-u)/(1-v); D=d*u/(1-u)-m*v/(1-v);
  }
};
int stat;
bool F(jet L,jet V,jet d,int reg){
 auto m=2+d,c=frac(4,5),t=sq(L)*V,k=L*V,r=sq(t);
 if((t-frac(7,320)).lo()>0 || (k-frac(27,200)).lo()>0)return true;
 auto cc=twoCos((frac(314159265,100000000)+frac(35897932,100000000)/1e8)/m);
 auto A=2-sq(cc)-cc,B=2-2*cc+cb(cc);
 auto rho=(pw(c,-2*d)-fw(c))*(1-fw(c*t)*pospow(c*t,2*d))/((1-fw(L)*pospow(L,2*d))*(1-fw(k)*pospow(k,2*d)));
 FD H1(L,d,m),H2(c*t,d,m),H3(k,d,m),H4(c,d,m);
 auto g=(H1.H+rho*r*sq(V)*H2.H-r*sq(V)*(H3.H+rho*H4.H))/(1-r);
 auto p1=H1.D*H1.H+rho*r*sq(V)*H2.D*H2.H,pr=sq(V)*((2-H3.D)*H3.H+rho*H4.D*H4.H);
 auto K=(g-p1)/(1-r),Q=(2*g-p1-pr)/sq(1-r);
 auto gap=frac(501,250)-frac(237,100)*pospow(L,2*d)-sq(V)*(frac(109,50)-frac(27,10)*pospow(k,2*d))-Q;
 if(verbose)printf("L=%.6g V=%.6g d=%.6g t=%.6g Q=%.6g K=%.6g gap=%.6g\n",L.c,V.c,d.c,t.c,Q.c,K.c,gap.c);
 stat=0;
 if(!(K.lo()>0&&Q.lo()>0&&gap.lo()>0))return false;
 auto high=[&](jet U, jet i, jet D){
   auto P3=U*(-(A+2*B*i+3*A*sq(i)+4*cb(i))+D*(A+2*(B+1)*i+3*A*sq(i)+2*cb(i)))/(1-sq(i));
   return Pair{{(D-1)*fw(U),(D-1)*(A+2*i)*cb(U),((D-1)*(B+2*A*i+3*sq(i))-D*sq(i))*sq(U),P3,-D},
   {fw(U),A*cb(U),B*sq(U),A*U,1}};
 };
 auto H=sum(mul(H1.H,high(1,L,H1.D)),mul(rho*r*sq(V)*H2.H,high(c*k,c*t,H2.D)));
 auto top=H.num+K*(H.den*poly{1,2*L,sq(L)});
 if(top[9].lo()<0)top[9]=0;
 if(top[10].lo()<0)top[10]=0;
 auto cut=reg?frac(7,5):frac(11,5);
 auto amp=reg?poly{frac(22,100),frac(64,100),frac(65,100)}:poly{frac(30,100),frac(80,100),frac(64,100)};
 stat=1;
 if(!check(top,inv(cut),false))return false;
 stat=2;
 auto Bc=high(c,c,H4.D);
 reverse(Bc.num.a,Bc.num.a+5); reverse(Bc.den.a,Bc.den.a+5);
 auto D=2-H3.D;
 // Hk underestimates the exact coefficient by dropping a positive term.
 auto Hk=-(A+2*B*k+3*A*sq(k)+4*cb(k))/(1-sq(k))-D*(A+2*k);
 auto Ak=poly{0,0,-D*sq(k),Hk*sq(k),(D-1)*(B*sq(k)+2*A*k+3)-D,(D-1)*(A*k+2),D-1};
 auto Qk=poly{1,A,B,A,1};
 // Scale coefficient i by k^(-max(4-i,0)), also during convolution.
 auto conv=[&](poly p,poly q){
    poly z;z.n=p.n+q.n;
    for(int i=0;i<=p.n;++i){jet a=p[i];for(int j=0;j<=q.n;j++){
      z[i+j]=z[i+j]+a*q[j];
      if(i+j<4)a=a*k;
    }}
    return z;
 };
 auto P=H3.H*conv(Ak,Bc.den)+conv(Qk,(rho*H4.H)*(Bc.num*poly{0,0,1})+jet(-1)*(Bc.den*amp));
 for(int i=P.n-1;i>=0;i--)for(int j=i;j<P.n;j++)P[j]=P[j]+(j<4?cut:cut*k)*P[j+1];
 for(int j=0;j<=P.n;++j)if(!(P[j].lo()>=0)){if(verbose)printf("j=%d %.6g\n",j,P[j].lo());return false;}
 return true;
}

jet upperpow(jet x, jet p){ // upper only, p>=0
 auto t=min(1.,x.hi()),a=max(0.,p.lo());
 if(!(t>0))throw big{};
 return jet(a==0 || t==1?1.:pw(t,a).hi());
}
bool Z(jet a,jet g,jet d,int reg){
 auto h=1-d,n=2-d,m=2+d,c=frac(4,5),e=2*d-1;
 auto j=a*g,t=a*j,r=sq(t),J=sq(j),M=pospow(j,2*n),B=pospow(a,2*n);
 if((t-frac(7,320)).lo()>0)return true;
 auto d0=frac(41,50);
 auto C=pospow(a,2*d),u=pospow(j,2*d),S=pospow(g,2*h);
 auto U=h-d*u/(1-u)+n*M/(1-M),A=2*U/(1-J),Z1=J*A,L=1-A-Z1;
 auto U0=h-d*C/(1-C)+n*B/(1-B),C0=2*U0/(1-sq(a)),A0=sq(a)*C0,L0=1-C0-A0,D0=1+U0;
 auto f0=C,f1=(1-M)*(1-C),FF=f0+f1,pr=d*f0+D0*f1;
 auto E=(1-B)*(1-u),f=B+E,p1=d*B+(1-U)*E;
 auto G=(f-fw(a)*pospow(g,2*d)*FF)/(1-r),K=(G-p1)/(1-r),Q=(pr+S*(p1-2*G))/sq(1-r);
 auto kc=pw(c,2*m),T=pospow(t,m);
 auto vmden=(1-kc)*sq(C)*T+(1-B)*upperpow(g,2-3*d)/(1-M*B);
 auto sm=reg==2;
 auto V=sm?frac(4,5)*a:pw((1-kc)*sq(C)/vmden,inv(m));
 if(!sm&&((V-d0).lo()>0||(reg&&(V*sq(frac(23,100))-t).lo()>0)))return true;
 auto cut=reg==1?frac(7,5):frac(11,5);
 auto amp=reg==1?poly{frac(22,100),frac(64,100),frac(65,100)}:poly{frac(30,100),frac(80,100),frac(64,100)};
 if(verbose)printf("a,g,d %.6g %.6g %.6g t %.6g V %.6g U %.6g p-f %.6g K %.6g Q %.6g\n",a.c,g.c,d.c,t.c,V.c,U.c,(pr-FF).c,K.c,Q.c);
 stat=3;
 if(!(K.lo()>0&&A.lo()>0&&C0.lo()>0))return false;
 auto z0=a*pospow(g,.5)*frac(11,10)/cut;
 // z0=(11/10)*a*sqrt(g)/cut <= sqrt(t/.82)/cut
 auto Zr=A*a*pospow(g,frac(3,2))*cut*frac(10,11);
 auto I=sq(cut*frac(10,11))*sq(a)*(g*(K+f/(1-r))-upperpow(g,e)*FF/(1-r));
 poly high{
   Zr*I,(L+2*Z1)*I,
   (A+2*L)*z0*I+Zr*(K-E*(1+2*U)),
   (1+2*U)*K-2*h*B*A,A*K*z0};
 if(high[4].lo()<0) high[4]=0;
 if(!check(high,1,false))return false;
 stat=4;
 poly QA{1-e,e},QB{A0,L0,C0},PA{-d*(1-e),-h*e},PB{-D0*A0,U0*(2*D0-1),U0*C0};
 auto N=f0*(PA*QB)+f1*(PB*QA);
 if(sm){
   if(!( (4*N[1]-(1-e)*C0*pr).lo()>=0&&N[2].lo()>=0&&(pr-FF).lo()>=0
       && (U0*(2*D0-1)+D0*L0).lo()>=0&&D0.hi()<=2))return false;
   return g.lo()>=.50 || Q.lo()>=.25;
 }
 auto k0=pospow(t*V,.5)*cut;
 auto N1=N;
 if((pr-FF).lo()>=0) N1[3]=0;
 if(check(N1,k0,false))return true;
 if(!(Q.lo()>0))return false;
 stat=5;
 auto qmax=frac(501,250)-frac(237,100)*pospow(t/d0,d)-sq(V)*(frac(109,50)-frac(27,10)*pospow(t*d0,d));
 if(!(qmax.lo()>0))return false;
 auto P=(sq(V)*Q)*(amp*QA*QB)+qmax*(N*poly{0,0,1});
 if((sq(V)*Q*amp[2]+qmax*(pr-FF)).lo()>=0)P[5]=0;
 return check(P,k0,false);
}

long long CNT[10],visits;int dm;
struct box{
 double lo[3]={0},hi[3]={1,1,1};
 jet V(int i)const{return jet::var(.5*(lo[i]+hi[i]),.5*(hi[i]-lo[i]),i);}
};
int reg=0;
bool verify(const box &b,int depth){
 dm=max(dm,depth);
 jet j=reg?frac(23,100)+frac(19,100)*b.V(0):frac(23,100)*b.V(0),s=frac(41,50)*b.V(1),d=b.V(2)/6+.5;
 if(reg>=2){j=reg==4?frac(1,50)*b.V(0):frac(1,50)+frac(19,25)*b.V(0);s=b.V(1);}
 visits++;
 double sc[3]={j.rad()*2, .7*b.V(1).rad(),3*d.rad()};
 if(reg>=2){sc[1]=.85*s.rad();sc[2]=5*d.rad();}
 try{
  if(reg<2?F(j,s,d,reg):Z(j,s,d,reg-2)){CNT[1]++;return true;}
 }catch(big&){}
 if(depth>54){
  printf("FAIL j %.16g(%.2g) s %.16g(%.2g) d %.16g(%.2g) stat %d\n",j.c,j.rad(),s.c,s.rad(),d.c,d.rad(),stat);
  verbose=2;
  
  return false;
 }
 int i=max_element(sc,sc+3)-sc;assert(b.hi[i]-b.lo[i]>=0x1p-48);
 box b1=b,b2=b;b1.hi[i]=b2.lo[i]=.5*(b.lo[i]+b.hi[i]);
 return verify(b1,depth+1)&&verify(b2,depth+1);
}
int go(){
 static_assert(numeric_limits<double>::is_iec559&&numeric_limits<double>::digits==53);
 assert(fegetround()==FE_TONEAREST);
 for(reg=0;reg<5;reg++){
  box z;
  dm=0;visits=0;for(auto &a:CNT)a=0;
  auto a=clock();
  feclearexcept(FE_ALL_EXCEPT);
  bool ok=verify(z,0);if(!ok)return 1;
  assert(!fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
  printf("R%d: %s, leaves=%lld, vmax=%d nodes=%lld time=%.2f\n",reg,ok?"PASS":"FAIL",CNT[1],dm,visits,(clock()-a)/(double)CLOCKS_PER_SEC);fflush(stdout);
 }
 return 0;
}
}
int main(){return tail::go();}
