// L19d; run from this directory:
// g++ -std=c++17 -O3 -frounding-math -ffp-contract=off check_l19d.cpp -o /tmp/check_l19d && /tmp/check_l19d
// check_r12.cpp SHA256 3d8da39e2f8e1139822e92dce8e69fc7bfcddb0711dc6cfb98c14a1ac87ce7bd.
// The included test driver is renamed and NEVER called; the compiler may
// warn that this unused renamed driver does not have an explicit return.
#define main r12_certificate
#include "check_r12.cpp"
#undef main
// Exact two-term rational density tilt 4*Z from L19c, not an additional available potential.
datum Zminus(Cell &c,bool low){
 jet v=low?c.t:1,h=1-c.AA;
 jet B=(2263+839*h)/2500,C=h*(357+1016*h)/250,D=h*(321+642*h)/250;
 datum out{v*B,1.5*v*B, {{.5*v*B,v*B},{1}}};
 for(int i=0;i<2;i++){
   jet l=i==0?.25:1.25,w=i==0?C:D;
   jet H=w*l*v/(v+l),k=.5*l/(v+l);
   out=out+datum{H,(1+k)*H,{{H*k*l,H*l*(.5+k)},{l,v}}};
 }
 return out;
}
datum scaled(jet w,datum d){return {w*d.f,w*d.p,mul(w,d.rem)};}
int good(Cell &c,jet eta,jet cut){
 auto G=[&](bool low){
  datum F=c.Fpart(low,true)+c.Fpart(low,false);
  return F+scaled(eta,Zminus(c,low));
 };
 val V(G(true),G(false),c.t,c.b);
 if(V.q.lo()<=0)return -1;
 for(bool low:{true,false})if(!check(V.shiftq(low).num,low?c.t/cut:cut,low))return low?-2:-3;
 return 1;
}

int cert(Cell &c) {
 c.initF();
 return good(c,frac(7,25),frac(3,5)*c.L);
}
long long leaf[2];
bool fill(const box &b,int depth){
 dm=max(dm,depth);
 jet t=b.V(0),w=b.V(1),d=b.V(2)/6+.5;
 jet s=frac(41,50);
 if(reg==0){t=frac(19,100)+frac(21,100)*t;w=frac(3,10)*w;}
 if(reg==1){t=frac(7,40)+frac(9,40)*t;w=frac(3,10)+frac(1,5)*w;s=frac(23,25);}
 int ans=-1;visits++;
 double sc[3]={t.rad()/t.c,.6*w.rad()/(w.c+t.c*t.c*t.c*.25),8*d.rad()};
 try{
  if(reg==0 && (w-frac(6,5)*pw(t,2+d)).hi()<0){leaf[0]++;return true;}
  Cell c(t,w,d,s,.5+frac(3,10)*t);
  ans=cert(c);
  if(ans>0){leaf[1]++;return true;}
 }catch(big&){ans=-3;}
 if(depth>67){
  printf("FAIL t %.16g(%.2g) w %.16g(%.2g) d %.16g(%.2g) ans %d\n",t.c,t.rad(),w.c,w.rad(),d.c,d.rad(),ans);fflush(stdout);
  return false;
 }
 int i=max_element(sc,sc+3)-sc; assert(b.hi[i]-b.lo[i]>=0x1p-48);
 box b1=b,b2=b;b1.hi[i]=b2.lo[i]=.5*(b.lo[i]+b.hi[i]);
 return fill(b1,depth+1)&&fill(b2,depth+1);
}
int main(){
 static_assert(numeric_limits<double>::is_iec559&&numeric_limits<double>::digits==53);
 assert(fegetround()==FE_TONEAREST);
 for(reg=0;reg<2;++reg){
  box z;
  dm=0;visits=0;leaf[0]=leaf[1]=0;
  auto a=clock();
  feclearexcept(FE_ALL_EXCEPT);
  bool ok=fill(z,0); if(!ok)return 1;
  assert(!fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
  assert(visits==2*(leaf[0]+leaf[1])-1);
  printf("L19d.%d: PASS (%lld/%lld), vmax=%d nodes=%lld time=%.2f\n",reg,leaf[0],leaf[1],dm,visits,(clock()-a)/(double)CLOCKS_PER_SEC);fflush(stdout);
 }
}
