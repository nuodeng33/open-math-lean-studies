// L20e. g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_l20e.cpp -o /tmp/check_l20e && /tmp/check_l20e
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main r12_not_called
#include "check_r12.cpp"
#undef main
#pragma GCC diagnostic pop

namespace l20e {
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
bool stretch(jet L,jet V,jet d) {
 auto n=2-d,m=2+d,k=L*V,t=L*k,r=sq(t),s=frac(11,20),c=frac(7,10);
 if((t-frac(7,320)).lo()>0)return true;
 jet cc=twoCos((frac(314159265,100000000)+frac(35897932,100000000)/1e8)/m);
 At A(L,d,m,cc),T(c*t,d,m,cc),B(k,d,m,cc),C(c,d,m,cc);
 auto rho=(pw(c,-2*d)-fw(c))*(1-T.C)/((1-A.C)*(1-B.C));
 auto F=A.hig()+T.hig(rho*fw(k)),G=C.hig(rho);
 auto f0=sq(V)*(B.H+G.f),p0=sq(V)*((1+B.U)*B.H+G.p);
 auto g=(F.f-r*f0)/(1-r),K=(g-F.p)/(1-r),q=(2*g-p0-F.p)/sq(1-r);
 if(verbose)printf("L %.8g V %.8g d %.8g k %.8g Q %.8g K %.8g mid %.8g\n",L.c,V.c,d.c,k.c,q.c,K.c,(F.f+K*(1-r)-f0).c);
 if(!(K.lo()>0 && q.lo()>0 && (F.f+K*(1-r)-f0).lo()>=0))return false;
 At W(s,d,m,cc),Y(2*L,d,m,cc);
 if(verbose)printf("at cuts %.8g %.8g\n",(W.H*sq(s)-sq(L)*(F.p+2*K)).c,(4*Y.H-F.p-2*K).c);
 if((W.H*sq(s)-sq(L)*(F.p+2*K)).lo()<0 || (4*Y.H-F.p-2*K).lo()<0)return false;
 auto high=F.rem.num+K*(ONE2*F.rem.den);
 if(!check(high,.5,false))return false;
 JetQ Z(k,B.U,cc);
 reverse(G.rem.num.a,G.rem.num.a+5);reverse(G.rem.den.a,G.rem.den.a+5);
 auto low=B.H*(Z.R*G.rem.den)+Z.Q*G.rem.num;
 auto p=B.H*Z.p(1,0);
 auto u=G.rem.den,v=G.rem.num;
 low[0]=p[0]*u[0]+Z.M*sq(k)*v[0];
 low[1]=k*(p[1]*u[0]+p[0]*u[1]+Z.N*v[0]+Z.M*sq(k)*v[1]);
 for(int i=7;i>=0;i--)for(int j=i;j<8;j++)low[j]=low[j]+(j<2?inv(s):k/s)*low[j+1];
 if(verbose){for(int i=0;i<=8;i++) printf(" %.6g",low[i].c);puts("");}
 for(int i=0;i<=8;i++)if(!(low[i].lo()>=0))return false;
 return true;
}

bool comp(jet a,jet j,jet d) {
 auto n=2-d,h=1-d,t=a*j,J=sq(j);
 if((t-frac(7,320)).lo()>0 || (j-a).lo()>0)return true;
 auto C=pospow(a,2*d),B=pospow(a,2*n),M=pospow(j,2*n),D=pospow(j,2*d);
 if((pospow(a,2*n/h)-sq(frac(7,320))*pw(1+sq(frac(7,320)),inv(h))).lo()>0)return true;
 auto E=(1-B)*(1-D),f1=(1-M)*(1-C);
 auto U0=h-d*C/(1-C)+n*B/(1-B),U=h-d*D/(1-D)+n*M/(1-M);
 jet cc=-twoCos((frac(314159265,100000000)+frac(35897932,100000000)/1e8)*(1-inv(n)));
 JetQ W1(j,U,cc),W0(a,U0,cc);
 auto TF=f1*U0-C*h,eps0=frac(101,100)*pospow(a,frac(11,4));
 if(verbose)printf("a %.6g j %.6g d %.6g TF %.6g EPS %.6g\n",a.c,j.c,d.c,TF.c,eps0.c);
 if(TF.lo()<0 || (E*U-fw(a)/(1-sq(t))).lo()<=0 || (E*U-eps0*j).lo()<0)return false;
 auto low=W0.p(f1,C*h);
 low[0]=-(f1*(1+U0)+h*C)*W0.M;
 low[3]=low[4]=0;
 if(!check(low,frac(11,5),false))return false;
 auto RR=W1.p(E,0);
 RR[1]=j*RR[1];RR[3]=j*RR[3];RR[4]=J*RR[4];
 auto o=2*W1.M*j-cc*W1.A*(1-W1.B*(1+J));
 poly QQ{W1.M*j,W1.N,o,W1.N,W1.M*j};
 auto high=poly{0,0,1}*RR+(-eps0)*(QQ*poly{1,2*j,J});
 high[5]=high[6]=0;
 if(!check(high,frac(17,25),false))return false;
 return true;
}
bool check1(jet a,jet j,jet d,int cse){return cse?comp(a,j,d):stretch(a,j,d);}
long long CNT[10],visits;int dm;
struct box{
 double lo[3]={0},hi[3]={1,1,1};
 jet V(int i)const{return jet::var(.5*(lo[i]+hi[i]),.5*(hi[i]-lo[i]),i);}
};

int reg=0;
bool verify(const box &b,int depth){
 dm=max(dm,depth);
 jet j=(reg?frac(28,100):frac(34,100))*b.V(0),s=(reg?frac(15,100):frac(61,100))*b.V(1),d=(2+b.V(2))/6;
 visits++;
 double sc[3]={j.rad()*2, (reg?.33:.57)*b.V(1).rad(),5*d.rad()};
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
  printf("E%d: %s (%lld/%lld/%lld/%lld), vmax=%d nodes=%lld time=%.2f\n",reg,ok?"PASS":"FAIL",CNT[0],CNT[1],CNT[2],CNT[3],dm,visits,(clock()-a)/(double)CLOCKS_PER_SEC);fflush(stdout);
 }
 return 0;
}
}
int main(){return l20e::go();}
