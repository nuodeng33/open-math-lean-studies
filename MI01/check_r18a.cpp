// MI-01 R18a. See R12 arithmetic contract. C++17, no fast-math or FMA.
// g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_r18a.cpp -o /tmp/check_r18a && /tmp/check_r18a
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main r12_unused
#include "check_r12.cpp"
#undef main
#pragma GCC diagnostic pop
namespace cap18 {
bool test(jet p,jet z,int N){
 jet s=abs(N)==6?1+z/8:frac(9,8)+3*z/8, q=6/s, K=q-1;
 jet x=N<0?0:-(1+23*p)*ln(2);
 jet t=N<0?.5+p/4:ex(x);
 jet h=N<0?pw(t,3-s):ex((3-s)*x);
 jet A=3*(2-s)-3*(4-s)*t+h*((6-s)*(1+t)-4*(3-s)*cb(t)+2*(3-s)*fw(t));
 jet D=(3-s)*(1-h)*(s*(1-h*cb(t))-(6-s)*(h-cb(t)));
 if(D.lo()<=0)throw big{};
 jet X=(1-t)*A/D;
 if(N<0)return (2*t-5*X).lo()>0;
 if((2*t-5*X).lo()>0)return true;
 jet r=ex(s*x),K1=cb(t)*h,T=sq(cb(t)),V=ex((2-s)*x);
 jet L=K*(1+T)-2*r*(1-K1)/(1-r);
 jet dL=q*K*K1-2*(1-q*K1+K*T)/sq(1-r);
 jet U=(1-r)*(1-K1),dU=-1-K*sq(h)+q*K1;
 jet G=(1-sq(t))*(1-fw(t)),dG=-(q/3)*V*(1+2*sq(t)-3*fw(t));
 jet R=(L*dG-dL*G)/(dL*U-L*dU);
 jet E=N==6?(sq(s)-6*s+6)/(2*(3-s)):(4*sq(s)-25*s+30)/(8*(3-s));
 jet F=ex(E*x),g=(q-3)/(q-2);
 return ((N==6?frac(3,4):frac(1,2))*(frac(6,5)-t*F)*(R+X*V/g)-F*(X-R*t)).lo()>0;
}
long long count; int maxD;
bool rec(box b,int d,int N){
 maxD=max(maxD,d);
 jet p=b.V(0),s=b.V(1);
 try{if(test(p,s,N)){++count;return true;}}catch(big&){}
 if(d>42){printf("failed %.12g %.12g\n",p.c,s.c);return false;}
 int i=p.rad()*(N>0?8:1)>s.rad()?0:1;
 box u=b;b.hi[i]=u.lo[i]=.5*(b.hi[i]+b.lo[i]);
 return rec(b,d+1,N)&&rec(u,d+1,N);
}
int run(){
 static_assert(numeric_limits<double>::is_iec559&&numeric_limits<double>::digits==53);
 assert(fegetround()==FE_TONEAREST);
 for(int N:{-6,-8,6,8}){
  maxD=count=0;feclearexcept(FE_ALL_EXCEPT);
  if(!rec(box{},0,N))return 1;
  assert(!fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
  printf("R18a %d: %lld leaves depth %d PASS\n",N,count,maxD);
 }
 return 0;
}
}
int main(){return cap18::run();}
