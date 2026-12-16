// L21. g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_l21.cpp -o /tmp/check_l21 && /tmp/check_l21
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main r12_not_called
#include "check_r12.cpp"
#undef main
#pragma GCC diagnostic pop

namespace l21 {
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
datum regular(jet v,jet cc,bool rev,jet H,jet R){
  auto h=sq(v),A=1/(1+h-cc*v),B=R-A;
  jet D=1-.5*(1-h)*R;
  poly p{A*h,1-A*(1+h),A},q{B*h,1-B*(1+h),B};
  poly Q=p*q;if(rev){reverse(Q.a,Q.a+5);D=2-D;}
  auto C=Q[0],a=Q[1],b=Q[2];
  poly P{(D-1)*C,(D-1)*(a+2*C),(D-1)*(b+2*a+3*C)-D*C,-D*(Q[3]+2*Q[4]),-D*Q[4]};
  return {H,D*H,{H*P,Q}};
}

struct At {
 jet y,d,m,cc,C,H,U;
 At(jet y,jet d,jet m,jet cc): y(y),d(d),m(m),cc(cc) {
  auto V=pospow(y,2*d);
  C=V*fw(y);
  H=(1-V)/(1-C);
  U=1-d*V/(1-V)+m*C/(1-C);
 }
 datum hig(jet eta=1){return regular(y,cc,false,eta*H,2*U/(1-sq(y)));}
};
struct dd{jet H,R;};
jet sint(jet x,bool top=false){
  if(x.ff()>2)throw big{};
  jet u=sq(x),a=0;
  for(int i=11;i>=0;--i){
    double c=top?2*i+2:1;
    for(int k=2;k<=(top?2*i+3:2*i+1);k++)c/=k;
    a=a*u+jet(c);
  }
  a.r+=eps;return a;
}
dd hf(jet v,jet d,jet m){
  jet l=-ln(v);
  if(l.hi()>.56){
    auto V=ex(-2*d*l),W=ex(-2*m*l);
    return {(1-V)/(1-W),2*(1-d*V/(1-V)+m*W/(1-W))/(1-sq(v))};
  }
  jet x=d*l,y=m*l,u=sint(x),w=sint(y),b=.5*(sq(m)*sint(y,true)/w-sq(d)*sint(x,true)/u);
  return {d*u/(m*sq(v)*w),b/(v*sint(l))};
}

bool stretch0(jet L,jet V,jet d,jet c,int reg) {
 auto n=2-d,m=2+d,k=L*V,t=L*k,r=sq(t),s=frac(11,20);
 if((t-frac(1,200)).lo()>0)return true;
 jet cc=twoCos((frac(314159265,100000000)+frac(35897932,100000000)/1e8)/m);
 At A(L,d,m,cc),T(c*t,d,m,cc),B(k,d,m,cc);
 auto tm=hf(c,d,m);
 auto rho=(pw(c,-2*d)-fw(c))*(1-T.C)/((1-A.C)*(1-B.C));
 auto F=A.hig()+T.hig(rho*fw(k)),G=regular(c,cc,false,rho*tm.H,tm.R);
 auto f0=sq(V)*(B.H+G.f),p0=sq(V)*((1+B.U)*B.H+G.p);
 auto g=(F.f-r*f0)/(1-r),K=(g-F.p)/(1-r),q=(2*g-p0-F.p)/sq(1-r);
 if(verbose)printf("L %.8g V %.8g d %.8g c %.8g k %.8g Q %.8g K %.8g mid %.8g\n",L.c,V.c,d.c,c.c,k.c,q.c,K.c,(F.f+K*(1-r)-f0).c);
 if(reg==0)return q.lo()>0;
 if(reg==1)return q.hi()<0;
 if(reg==3&&!(q.lo()>0&&q.hi()<=2.01))return false;
 if(!(K.lo()>0 && (F.f+K*(1-r)-f0).lo()>=0))return false;
 At W(s,d,m,cc),Y(2*L,d,m,cc);
 if(verbose)printf("at cuts %.8g %.8g\n",(W.H*sq(s)-sq(L)*(F.p+2*K)).c,(4*Y.H-F.p-2*K).c);
 if((W.H*sq(s)-sq(L)*(F.p+2*K)).lo()<0 || (4*Y.H-F.p-2*K).lo()<0)return false;
 auto high=F.rem.num+K*(ONE2*F.rem.den);
 if(!check(high,.5,false))return false;
 jet e0=reg==3?frac(64,100):jet(0),e2=reg==3?frac(18,100):jet(0);
 auto T0=regular(k,cc,true,B.H,2*B.U/(1-sq(k)))+G;
 auto low=T0.rem.num+poly{-e0,0,-e2}*T0.rem.den;
 if(!check(low,frac(1,5),true))return false;
 return T0.p.lo()>0&&(W.H-e2-(e0+T0.p)/25-T0.f/625).lo()>0;
}
bool check1(jet a,jet j,jet d,int reg){
 if(reg==3)return stretch0(a*frac(16,100),j*frac(74,100),d,frac(92,100),reg);
 jet v=reg==0?frac(8,10):frac(103,100);
 jet L=a*frac(8,100);
 if(reg==2){v=hull(.8-1.e-8,1.03+1.e-8);}
 return stretch0(L,v,d,(68+32*j)/100,reg);
}
bool comp(jet a,jet g,jet d,int reg){
 jet j=a*g,t=a*j;
 if((t-frac(1,200)).lo()>0 ||(j-frac(42,1000)).lo()>0)return true;
 jet n=2-d,h=1-d,m=2+d,z=sq(a),r=sq(t),J=sq(j),S=pospow(g,2*h);
 if((frac(3,4)*pospow(a,4*d)-pospow(g,2-3*d)).lo()>0)return true;
 auto C=pospow(a,2*d),B=pospow(a,2*n),M=pospow(j,2*n),D=pospow(j,2*d);
 auto E=(1-B)*(1-D),f1=(1-M)*(1-C);
 auto U0=h-d*C/(1-C)+n*B/(1-B),U=h-d*D/(1-D)+n*M/(1-M);
 jet cc=-twoCos((frac(314159265,100000000)+frac(35897932,100000000)/1e8)*(1-inv(n)));
 JetQ W1(j,U,cc),W0(a,U0,cc);
 auto f=B+E,p1=d*B+(1-U)*E,F=C+f1,T=d*C+(1+U0)*f1;
 auto G=(f-fw(a)*pospow(g,2*d)*F)/(1-r),K=(G-p1)/(1-r),Qbar=(T+S*(p1-2*G))/sq(1-r);
 jet eps0=frac(9,8)*pospow(a,frac(5,2));
 if(verbose)printf("a %.8g g %.8g j %.8g d %.8g eps %.8g K %.8g Q %.8g\n",a.c,g.c,j.c,d.c,eps0.c,K.c,Qbar.c);
 if((E*U-eps0*j).lo()<=0 || K.lo()<=0 || Qbar.lo()<=0)return false;
 auto RR=W1.p(E,0);
 RR[1]=j*RR[1];RR[3]=j*RR[3];RR[4]=J*RR[4];
 auto o=2*W1.M*j-cc*W1.A*(1-W1.B*(1+J));
 poly QQ{W1.M*j,W1.N,o,W1.N,W1.M*j};
 auto high=poly{0,0,1}*RR+(-eps0)*(QQ*poly{1,2*j,J});
 high[5]=high[6]=0;
 if(!check(high,1,false))return false;
 if(a.hi()<=.05&&Qbar.lo()>.5&&(f1*U0-C*h).lo()>0) {
  auto sam=W0.p(f1,C*h);
  sam[0]=-(f1*(1+U0)+h*C)*W0.M;
  sam[3]=sam[4]=0;
  if(check(sam,frac(11,5),false))return true;
 }
 auto low=W0.p(f1,C*h);
 low[0]=-(f1*(1+U0)+h*C)*W0.M;low[3]=z*low[3];low[4]=sq(z)*low[4];
 poly Q{W0.M,W0.N,W0.O,z*W0.N,sq(z)*W0.M};
 jet den=pospow(a*t,m)+pospow(j,2-3*d)/(1-pw(frac(92,100),2*m));
 if(den.hi()>=1)return false;
 jet vv=pospow(den,2/m);
 if(verbose)printf("V bound %.8g q %.8g\n",vv.c,Qbar.c);
 auto poly0=Qbar*(poly{frac(18,100),0,sq(z)*frac(64,100)}*Q)+frac(201,100)*z*vv*(poly{0,0,1}*low);
 if((sq(z)*frac(64,100)*Qbar+frac(201,100)*z*vv*(f1*U0-C*h)).lo()>=0)poly0[5]=poly0[6]=0;
 if(W0.M.lo()<0){ // the exact constant is Qbar * (18/100) * mu >= 0
    poly0[0]=0;
 }
 if(!check(poly0,0,false))return false;
 return true;
}
long long CNT[10],visits;int dm;

struct box{
 double lo[3]={0},hi[3]={1,1,1};
 jet V(int i)const{return jet::var(.5*(lo[i]+hi[i]),.5*(hi[i]-lo[i]),i);}
};

int reg=0;
bool verify(const box &b,int depth){
 dm=max(dm,depth);
 jet j=reg==4?frac(46,100)*b.V(0):b.V(0),s=reg==4?frac(35,100)*b.V(1):b.V(1),d=(2+b.V(2))/6;
 visits++;
 double sc[3]={j.rad()*2, (reg==4||!reg?.57:.33)*b.V(1).rad(),5*d.rad()};
 try{
  if(reg==4?comp(j,s,d,reg):check1(j,s,d,reg)){CNT[1]++;return true;}
 }catch(big&){}
 if(depth>60){
  printf("FAIL j %.16g(%.2g) s %.16g(%.2g) d %.16g(%.2g)\n",j.c,j.rad(),s.c,s.rad(),d.c,d.rad());
  verbose=2;
  try{if(reg==4)comp(j.c,s.c,d.c,reg);else check1(j.c,s.c,d.c,reg);}catch(big&){puts("overflow");}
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
  printf("A%d: %s (%lld/%lld/%lld/%lld), vmax=%d nodes=%lld time=%.2f\n",reg,ok?"PASS":"FAIL",CNT[0],CNT[1],CNT[2],CNT[3],dm,visits,(clock()-a)/(double)CLOCKS_PER_SEC);fflush(stdout);
 }
 return 0;
}
}
int main(){return l21::go();}
