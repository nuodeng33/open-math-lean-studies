// g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_l20c.cpp -o /tmp/check_l20c && /tmp/check_l20c
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main r12_not_called
#include "check_r12.cpp"
#undef main
#pragma GCC diagnostic pop
namespace l20c {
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

int cert(FF &ff,bool sh,jet cut0){
 val J(ff.eval(true,sh),ff.eval(false,sh),ff.t,ff.b);
 if(J.q.lo()<=0)return -1;
 auto cut=cut0;
 for(bool low:{true,false}){
  auto V=J.shiftq(low);
  if(!check(V.num,low?ff.t/cut:cut,low))return low?-2:-3;
 }
 return 1;
}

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
int cert(ZZ &J,jet c){
 jet t=J.t,b=J.b,r=sq(t);
 val Z(J.eval(true),J.eval(false),t,b);
 bool z=Z.q.hi()>=0;
 if(verbose)printf("Z %.10g (%.3g), t=%.8g w=%.8g d=%.8g b=%.8g\n",Z.q.c,Z.q.rad(),t.c,J.w.c,J.d.c,b.c);
 jet cut=pw(t,.5);
 for(bool low:{true,false})if(z||verbose) {
   auto V=Z.shiftq(low);
   if(low&&V.num[0].lo()<0&&(b*(Z.lo.p-Z.lo.f+r*Z.k)+r*Z.q*(b*(r-2)-1)).lo()>=0)V.num[0]=0;
   if(!low&&V.num[V.num.n].lo()<0&&(Z.k+(r+b)*Z.q).lo()>=0)V.num[V.num.n]=0;
   if(!check(V.num,cut,low))z=false;
  }
 if(z&&Z.q.lo()>=0)return 1;
 FF ff(t,J.w,J.d,c,b,false);
 val F(ff.eval(true,false),ff.eval(false,false),t,b);
 if(verbose)printf("F %.10g (%.3g) L=%.8g\n",F.q.c,F.q.rad(),ff.L.c);
 if(F.q.lo()<=0&&!verbose)return -1;
 bool f=true;cut=ff.L*frac(3,5);
 for(bool low:{true,false}) if(!check(F.shiftq(low).num,low?t/cut:cut,low))f=false;
 if(f&&F.q.lo()>0)return 2;
 bool alpha=(z||Z.q.hi()<=0)&&F.q.lo()>0;
 for(bool low:{true,false}){
   auto V=sum(mul(F.q,Z.curv(low)),mul(-Z.q,F.curv(low)));
   if(low && V.num[0].lo()<0&&(F.q*(Z.lo.p-Z.lo.f+r*Z.k)-Z.q*(F.lo.p-F.lo.f+r*F.k)).lo()>=0)V.num[0]=0;
   if(!low&&V.num[V.num.n].lo()<0&&(F.q*Z.k-Z.q*F.k).lo()>=0)V.num[V.num.n]=0;
   if(!check(V.num,low?t/cut:cut,low))alpha=false;
 }
 if(alpha)return 3;
 return -2;
}

int mode;
bool go(const box &bb,int depth) {
 dm=max(dm,depth);
 jet t=bb.V(0),w=bb.V(1),d=(2+bb.V(2))/6;
 jet a=frac(13,20),c=frac(4,5);
 t=frac(7,320)+(frac(17,100)-frac(7,320))*t;w=mode<2?w/5:(2+3*w)/10;
 a=mode<2?frac(52,100)+frac(66,100)*(d-frac(1,3)):frac(688,1000)-frac(3,10)*w;
 c=mode<2?frac(69,100):(76+34*w)/100;
 int ans=-4;visits++;
 double sc[3]={t.rad()/t.c,.7*w.rad()/(w.c+t.c*t.c*.25),7*d.rad()};
 try{
  if((w*(1+sq(t))-sq(t)).hi()<0){CNT[0]++;return true;}
  auto b=(sq(t)+w*(1-w)*sq(1-sq(t)))/a;
  if(mode%2==0){
   FF z(t,w,d,mode==0?frac(106,100):(1096-130*w)/1000,a,true);
   jet cut=pw(t,.5);
   ans=cert(z,true,cut);
   if(ans<0)ans=cert(z,true,(1+5*t)/4);
   if(ans<0)ans=cert(z,true,frac(3,5));
   if(ans<0&&depth>13)for(int c1:{108,104,105,107,103}){
    FF zz(t,w,d,frac(c1,100),a,true);
    ans=cert(zz,true,cut);
    if(ans<0)ans=cert(zz,true,frac(3,5));
    if(ans<0)ans=cert(zz,true,frac(1,4));
    if(ans>0)break;
   }
  }else{
   ZZ z(t,w,d,b);ans=cert(z,c);if(ans<0&&depth>14)ans=cert(z,frac(4,5));if(ans<0&&depth>17)ans=cert(z,frac(3,4)); if(ans<0&&depth>22) for(int c1:{82,77,65,85,72}) {ans=cert(z,frac(c1,100)); if(ans>0)break;}
  }
  if(ans>0){CNT[ans]++;return true;}
 }catch(big&){ans=-5;}
 if(depth>55){
  printf("FAIL %d t %.15f w %.15f d %.15f status %d\n",mode,t.c,w.c,d.c,ans);verbose=0;
  try{ZZ z(t,w,d,(sq(t)+w*(1-w)*sq(1-sq(t)))/a);cert(z,c);}catch(big&){}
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
  printf("C%d PASS %lld/%lld/%lld/%lld depth=%d sec=%.3f\n",mode,CNT[0],CNT[1],CNT[2],CNT[3],dm,(clock()-a)/(double)CLOCKS_PER_SEC);fflush(stdout);
 }
 return 0;
}
}
int main(){return l20c::run(0,4);}
