// g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_l21a.cpp -o /tmp/check_l21a && /tmp/check_l21a
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main r12_not_called
#include "check_r12.cpp"
#undef main
#pragma GCC diagnostic pop
namespace l21a {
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
 jet t,d,m,cc,L,y,rho,b,V,c,k,xi;
 FF(jet T,jet J,jet D,jet choice,jet shift,jet s):t(T),d(D),m(2+D),b(shift){
  cc=twoCos((frac(314159265,100000000)+frac(35897932,100000000)/1e8)/m);
  jet nu=choice, A=J+nu, z=1+nu*s, g=J/A;
  V=pw(z/(s+A),inv(m));L=pw(t/V,.5);k=L*V;
  auto h=nu/A;
  c=pw(h,inv(2*m));y=c*t;
  xi=pw(h,-d/m)*g*(1-h*sq(s))*z/((1-s*(s+J))*(1-s*z/(s+A)));
  rho=sq(t)*sq(V)*xi;
 }
 datum at(jet a,jet s,bool rev){
  auto h=hf(a,d,m);return regular(a,cc,rev,s*h.H,h.R);
 }
 datum eval(bool low){
   if(low)return at(k,sq(V),true)+at(c,sq(V)*xi,false);
   return at(L,1,false)+at(y,rho,false);
 }
};
struct ZZ{
  jet t,w,d,n,j,a,B,M,cc,b;
  ZZ(jet T,jet W,jet D,jet shift):t(T),w(W),d(D),n(2-D),b(shift){
    M=w+(1-w)*pw(t,2*n);j=pw(M,inv(2*n));a=t/j;
    B=pw(t,2*n)/M;
    cc=-twoCos((frac(314159265,100000000)+frac(35897932,100000000)/1e8)*(1-inv(n)));
  }
  datum eval(bool low){
    jet v=low?a:j,h=n-1,Y=pw(v,2*d),R=low?B:M,U=h-d*Y/(1-Y)+n*R/(1-R);
    jet scale=low?pw(a/j,2*h):jet(1),H=scale*(low?Y:B);
    datum P{H,d*H,{{-H*h},{1}}};
    return P+regular(v,cc,low,scale*(low?1-M:1-B)*(1-Y),2*U/(1-sq(v)));
  }
};

int cert(FF &ff,jet,jet w,jet cut,bool usez){
 jet t=ff.t, b=ff.b,r=sq(t);
 val F(ff.eval(true),ff.eval(false),t,b);
 if(F.q.lo()<=0)return -1;
 bool f=true;
 for(bool low:{true,false}){
  auto V=F.shiftq(low);
  if(!check(V.num,low?ff.k/cut:cut*ff.L,low)){f=false;break;}
 }
 if(f)return 2;
 if(!usez)return -2;
 ZZ J(t,w,ff.d,b);
 val Z(J.eval(true),J.eval(false),t,b);
 if(Z.q.hi()>=0)return -3;
 for(bool low:{true,false}){
  auto V=sum(mul(F.q,Z.curv(low)),mul(-Z.q,F.curv(low)));
  if(low && V.num[0].lo()<0&&(F.q*(Z.lo.p-Z.lo.f+r*Z.k)-Z.q*(F.lo.p-F.lo.f+r*F.k)).lo()>=0)V.num[0]=0;
  if(!low&&V.num[V.num.n].lo()<0&&(F.q*Z.k-Z.q*F.k).lo()>=0)V.num[V.num.n]=0;
  if(!check(V.num,low?ff.k/cut:cut*ff.L,low))return -4;
 }
 return 3;
}

int mode;
bool go(const box &bb,int depth) {
 dm=max(dm,depth);
 jet t=mode==0?(1+79*bb.V(0))/200:(8+bb.V(0))/20,ratio=bb.V(1),d=(2+bb.V(2))/6;
 int ans=-4;visits++;
 double sc[3]={t.rad()/t.c,.85*ratio.rad()/(ratio.c+.22),5*d.rad()};
 try{
  jet h=pw(t,d),s=h*sq(t),J=ratio/h*(1-sq(s))/(1+ratio*sq(t)),w=sq(t)*ratio/(1+ratio*sq(t));
  jet b=(sq(t)+w*(1-w)*sq(1-sq(t)))/(mode==0?frac(13,20):frac(49,100));
  jet nu=mode==0?frac(17,10)+3*sq(t):frac(32,10);
  FF f(t,J,d,nu,b,s);ans=cert(f,b,w,frac(3,5),w.lo()>0);
  if(ans>0){CNT[ans]++;return true;}
 }catch(big&){ans=-5;}
 if(depth>46){
  printf("FAIL %d t %.15f ratio %.15f d %.15f status %d\n",mode,t.c,ratio.c,d.c,ans);verbose=0;
  return false;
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
  box z;dm=0;visits=0;for(auto &v:CNT)v=0;
  auto a=clock();feclearexcept(FE_ALL_EXCEPT);
  bool ok=go(z,0);if(!ok)return 1;
  assert(!fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
  assert(visits==2*(CNT[0]+CNT[1]+CNT[2]+CNT[3])-1);
  printf("L21a-%d PASS %lld/%lld/%lld/%lld depth=%d sec=%.3f\n",mode,CNT[0],CNT[1],CNT[2],CNT[3],dm,(clock()-a)/(double)CLOCKS_PER_SEC);fflush(stdout);
 }
 return 0;
}
}
int main(){return l21a::run(0,2);}
