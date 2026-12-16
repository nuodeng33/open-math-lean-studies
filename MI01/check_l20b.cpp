// g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_l20b.cpp -o /tmp/check_l20b && /tmp/check_l20b
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main r12_not_called
#include "check_r12.cpp"
#undef main
#pragma GCC diagnostic pop
namespace l20b {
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
datum regular(jet v,jet cc,bool rev,jet H,jet R){
  auto h=sq(v),A=1/(1+h-cc*v),B=R-A;
  jet D=1-.5*(1-h)*R;
  poly p{A*h,1-A*(1+h),A},q{B*h,1-B*(1+h),B};
  poly Q=p*q;if(rev){reverse(Q.a,Q.a+5);D=2-D;}
  auto C=Q[0],a=Q[1],b=Q[2];
  poly P{(D-1)*C,(D-1)*(a+2*C),(D-1)*(b+2*a+3*C)-D*C,-D*(Q[3]+2*Q[4]),-D*Q[4]};
  return {H,D*H,{H*P,Q}};
}
struct FF{
 jet t,d,m,cc,L,y,rho,b;
 FF(jet T,jet W,jet D,jet choice,jet shift,bool shortrow):t(T),d(D),m(2+D),b(shift){
  auto k=2*m,tk=pw(t,k),w=W;
  cc=twoCos((frac(314159265,100000000)+frac(35897932,100000000)/1e8)/m);
  if(shortrow){
   L=choice;
   jet a=pw(L,k),P=a-1+w*(1-tk),U=w*(1-tk)*a+tk*(a-1);
   y=t*pw(P/U,inv(k));
   rho=fw(y/L)*a*w*(1-w)*sq(1-tk)/(U*P);
  }else{
   auto c=choice,V=pw(c,k),P=1-V+w*V*(1-tk),R=(tk*(1-V)+w*(1-tk))/P;
   L=pw(R,inv(k));y=c*t;
   rho=pw(c,-2*d)*sq(P)*R*fw(t/L)/(w*(1-w)*sq(1-tk));
  }
 }
 datum at(jet ell,jet j,jet k,bool rev){
  auto v=rev?ell/j:j/ell;dd a=hf(v,d,m);
  return regular(v,cc,rev,a.H*k*(rev?sq(ell/sq(j)):inv(sq(ell))),a.R);
 }
 datum eval(bool low,bool sh){
   jet ell=low?t:1;
   return at(ell,L,1,sh||low)+at(ell,y,rho,sh&&low);
 }
};
int cert(FF &ff,bool sh){
 val J(ff.eval(true,sh),ff.eval(false,sh),ff.t,ff.b);
 if(J.q.lo()<=0)return -1;
 auto cut=sh?frac(3,5):frac(3,5)*ff.L;
 for(bool low:{true,false}){
  auto V=J.shiftq(low);
  if(!check(V.num,low?ff.t/cut:cut,low))return low?-2:-3;
 }
 return 1;
}
long long good,skips,visits0;
int mode;
bool go(const box &bb,int depth) {
 dm=max(dm,depth);
 jet t=bb.V(0),w=bb.V(1),d=(2+bb.V(2))/6;
 bool sh=mode==0||mode==4;
 jet a,c;
 if(mode<=1){t=(17+3*t)/100;w=(2+18*w)/100;
   a=frac(633,1000);c=sh?frac(43,40):frac(4,5);}
 else if(mode<=3){
   t=mode==2?(20+8*t)/100:(28+12*t)/100;
   w=(3+17*w)/100;a=frac(13,20);c=mode==2?frac(4,5):frac(22,25);
 }else{
   t=(17+23*t)/100; w=(2+3*w)/10;
   a=(688-300*w)/1000;
   c=sh?(1096-130*w)/1000:(76+34*w)/100;
 }
 int ans=-4;visits0++;
 double sc[3]={t.rad()/t.c,.8*w.rad()/(w.c+t.c*t.c),5*d.rad()};
 try{
  if(mode<=3 && (w*(1+sq(t))-sq(t)).hi()<0){skips++;return true;}
  auto b=sh?a:(sq(t)+w*(1-w)*sq(1-sq(t)))/a;
  FF z(t,w,d,c,b,sh);
  ans=cert(z,sh);
  if(ans>0){good++;return true;}
 }catch(big&){ans=-5;}
 if(depth>65){
  printf("FAIL %d t %.15f w %.15f d %.15f status %d\n",mode,t.c,w.c,d.c,ans);return false;
 }
 int i=max_element(sc,sc+3)-sc;
 assert(bb.hi[i]-bb.lo[i]>=0x1p-48);
 box left=bb,right=bb;
 left.hi[i]=right.lo[i]=.5*(bb.lo[i]+bb.hi[i]);
 return go(left,depth+1)&&go(right,depth+1);
}
int run(int start,int end){
 static_assert(numeric_limits<double>::is_iec559&&numeric_limits<double>::digits==53);
 assert(fegetround()==FE_TONEAREST);
 for(mode=start;mode<end;mode++){
  box z;dm=0;visits0=good=skips=0;
  auto a=clock();
  feclearexcept(FE_ALL_EXCEPT);
  bool ok=go(z,0);
  assert(!fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
  if(!ok)return 1;
  assert(visits0==2*(good+skips)-1);
  printf("M%d %s %lld/%lld depth=%d sec=%.3f\n",mode,ok?"PASS":"FAIL",skips,good,dm,(clock()-a)/(double)CLOCKS_PER_SEC);fflush(stdout);
 }
 return 0;
}
}
int main(){return l20b::run(0,6);}
