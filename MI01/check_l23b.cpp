// L23-B. g++ -std=c++17 -O3 -frounding-math -ffp-contract=off -I MI01 check_l23b.cpp -o /tmp/check_l23b && /tmp/check_l23b
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main r12_not_called
#include "check_r12.cpp"
#undef main
#pragma GCC diagnostic pop

namespace l23b {
jet hull(double a,double b){
 if(!(a<=b))throw big{};
 jet x=.5*(a+b);x.r=.5*(b-a)+eps*(abs(a)+abs(b));
 return x;
}

jet powi(jet v,int n){
 if(n==0)return 1;
 jet a=v;
 for(int k=1;k<n;k++)a=a*v;
 return a;
}
bool pos0(jet x){return x.lo()>0;}
poly Qx(jet v,int n){
 poly p;p.n=n;p[n]=1;for(int i=n;i>0;i--)p[i-1]=p[i]*v;return p;
}
poly low(jet v,int n){
 poly p;p.n=n;p[0]=1;for(int i=0;i<n;i++)p[i+1]=p[i]*v;return p;
}
pair<jet,jet> valp(jet v,int n,bool rev=false){
 jet s=1,d=0;
 for(int i=1;i<=n;i++){s=s*v+1;d=d*v+i;}
 // d=sum_i i v^(n-i), x derivative at x=1 of Qv.
 return {inv(s),(rev?d:n*s-d)/sq(s)};
}

// coefficient arrays below are indexed by X, with x=X^2.
int goal(jet v,jet a,jet e){
 jet j=powi(v,6),u=sq(a),b=cb(v)*a,r=sq(b),M=fw(j),T=powi(r,6),B=fw(u);
 if((b-frac(2,5)).lo()>0||(cb(a)-frac(104,100)*v).lo()>0||(j-frac(9,2)*powi(u,7)).lo()>0)return 1;
 jet g=5-6*cb(b)-3*fw(b)-6*powi(b,5),f=6+3*b+6*sq(b)-5*powi(b,5);
 jet h=3*(1+b+sq(b))*(1+2*b+4*sq(b)+2*cb(b)+fw(b));
 jet P=h+sq(b)*f,G=g-h*b;
 if(G.hi()<0 || (cb(v)*(1-B)*P-powi(a,7)*G*(1-M)).lo()>0)return 1;
 if((cb(a)-v*e).lo()>0||(v*e-cb(a)).lo()>0)return 1;
 if(v.lo()>0&&v.rad()<v.c*.2){jet ee=cb(a)/v;if(ee.rad()<e.rad())e=ee;}
 jet mu=hull(0,(frac(9,2)*powi(u,5)).hi());
 if(a.lo()>0&&a.rad()<a.c*.12){jet mm=j/fw(a);if(mm.rad()<mu.rad())mu=mm;}
 jet w=M*(1-B)/(1-M*B),ratio=(1-B)*(1-T)/(1-M*B),t6=sq(j)*powi(u,6);
 jet B0=frac(3,2),root=pw(B0,frac(1,6)),l=root*fw(v);
 jet Z=(B0-ratio-t6)/(B0*(1-ratio*M)-t6);
 jet z=pw(Z,frac(1,6)),y=r*z;
 jet a0=sq(e)/powi(root,5),eta0=a0*(1-Z)*(1-T*Z)/(z*(1-B0*M)*(1-t6/B0)),eta=eta0*sq(r);
 jet K=(1-B)*(1-M);
 auto [f0,p]=valp(l,5);auto [gf,o]=valp(y,5);auto [hf,b1]=valp(j,3);
 jet f1=f0+eta*gf+mu*(B+K*hf),p1=p+eta*o+mu*(B+K*(hf+b1));
 jet chi=sq(v)*u/root;
 auto [a2,b2]=valp(chi,5,true);auto [a3,b3]=valp(z,5);auto [a4,b4]=valp(u,3,true);
 jet fr=a0*a2+eta0*a3+u+K*a4,pr=a0*b2+eta0*b3+u+K*(a4+b4);
 jet d3=1-w*(1-cb(r)),d2=1-w*(1-sq(r));
 jet H0=2*cb(1-b)*(1+b)*(2*r+b+2)*(d3-b*d2),lambda=(2*(1-powi(b,5))*(b*p1+pr)-10*b*(f1-sq(r)*fr))/H0;
 jet aa=(lambda*(4*d3+6*d2)-2*p1)/5;
 jet beta=(sq(r)*(lambda*(d3+d2*r)-fr)-aa*powi(b,5)-lambda*(d3+d2)+f1+aa)/sq(1-powi(b,5));
 jet alpha=aa-2*beta,E=lambda*(d3+d2*r)-fr-alpha*b-beta*cb(r);
 if(verbose)printf("r %.10g w %.10g e %.10g mu %.10g fr %.10g pr %.10g lm %.9g alpha %.9g beta %.9g E %.9g\n",r.c,w.c,e.c,mu.c,fr.c,pr.c,lambda.c,alpha.c,beta.c,E.c);
 if(!pos0(lambda)||!pos0(alpha)||!pos0(E)||!pos0(beta))return -1;
 poly A=low(chi,5),D=Qx(z,5),C=low(u,3),base=A*D*C;
 poly small=base*poly{E,u,-lambda*d3,-lambda*d2*r,0,beta*cb(r)}
  +poly{0,0,0,0,0,1}*(C*(a0*D+eta0*A))
  +poly{0,0,0,0,K}*(A*D);
 array<jet,18> arr={};
 for(int i=0;i<18;i+=2)arr[i]=small[i/2];
 for(int i=5;i<18;i+=2)arr[i]=alpha*b*base[(i-5)/2];
 for(int k=0;k<4;k++){
  jet rt=k<2?jet(1):b;
  for(int i=1;i<18;i++)arr[i]=arr[i]+rt*arr[i-1];
 }
 for(int k=0;k<(v.hi()<.0049?16:18);k++){if(verbose)printf("lo%d %.9g\n",k,arr[k].c);if(!pos0(arr[k]))return -10-k;}
 jet h1=l+y+j,h2=l*h1+sq(y)+y*j+sq(j);
 array<jet,6> bigpoly={beta,0,beta*h1,0,beta*h2-lambda*d2,alpha};
 for(int k=0;k<4;k++){
  jet rt=k<2?jet(1):b;
  for(int i=1;i<=5;i++)bigpoly[i]=bigpoly[i]+rt*bigpoly[i-1];
 }
 for(int i=0;i<=5;i++)if(!pos0(bigpoly[i]))return -30-i;
 if(!pos0(bigpoly[5]-b*bigpoly[4]))return -36;
 if(v.hi()<.0049)return (lambda.hi()<7&&K.lo()>.9)?1:-37;
 poly q=Qx(l,5),s=Qx(y,5),h0=Qx(j,3),A0=q*s*h0;
 poly raw=A0*poly{sq(r)*E,r*u,-lambda*d3,-lambda*d2,0,beta}
  +poly{0,0,0,0,0,1}*(h0*(s+eta*q))
  +poly{0,0,0,0,mu*K}*(q*s);
 array<jet,29> ar={};
 for(int i=0;i<=28;i+=2)ar[i]=raw[i/2];
 for(int i=5;i<=28;i+=2)ar[i]=alpha*A0[(i-5)/2];
 for(int k=0;k<2;k++)for(int i=1;i<=28;i++)ar[i]=ar[i]+ar[i-1];
 if(v.lo()>.50){
  jet cur=bigpoly[5],nxt=bigpoly[4];
  for(int i=26;i>=18;i--){jet pr=ar[i+2]+b*(2*cur-b*nxt);if(!pos0(pr))return -80-i;nxt=cur;cur=pr;}
  return 1;
 }
 for(int i=20;i<=28;i++){if(verbose)printf("mid%d %.9g\n",i,ar[i].c);if(!pos0(ar[i]))return -40-i;}
 return 1;
}
long long vis=0, ok=0;
int md=0;
bool verify22(box b,int d){
 vis++;md=max(md,d);
 jet v=b.V(0),u=b.V(1),e=frac(104,100)*b.V(2);
 int k=0;try{k=goal(v,u,e);if(k>0){ok++;return true;}}catch(big&){}
 if(d>62){printf("fail %d %.12g %.12g %.12g rad %.3g %.3g %.3g\n",k,v.c,u.c,e.c,v.rad(),u.rad(),e.rad());
 verbose=1;try{printf("end %d\n",goal(v.c,u.c,e));}catch(big&){}
 return false;}
 double sc[3]={v.rad()*(v.lo()>.01?10:3),u.rad()*3,v.lo()>.01?0.:e.rad()};
 int i=max_element(sc,sc+3)-sc;
 assert(b.hi[i]-b.lo[i]>=0x1p-48);
 box l=b,h=b;l.hi[i]=h.lo[i]=.5*(b.lo[i]+b.hi[i]);
 return verify22(l,d+1)&&verify22(h,d+1);
}
int run(){
 static_assert(numeric_limits<double>::is_iec559&&numeric_limits<double>::digits==53);
 assert(fegetround()==FE_TONEAREST);
 box b;feclearexcept(FE_ALL_EXCEPT);
 bool p=verify22(b,0);
 assert(!fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
 if(!p)return 1;
 printf("OK: %lld %lld %d\n",ok,vis,md);
 return 0;
}
}
int main(){return l23b::run();}
