// L22-B. g++ -std=c++17 -O3 -frounding-math -ffp-contract=off -I MI01 check_l22b.cpp -o /tmp/check_l22b && /tmp/check_l22b
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main r12_not_called
#include "check_r12.cpp"
#undef main
#pragma GCC diagnostic pop

namespace l22b {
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
int goal(jet v,jet u,jet e){
 jet j=powi(v,7), r=j*u, M=powi(j,5), T=powi(r,7), B=powi(u,5);
 if((r-.5).lo()>0||(sq(u)-frac(103,100)*v).lo()>0||(j-frac(11,4)*fw(u)).lo()>0)return 1;
 jet P=4+r*(32+r*(88+r*(156+r*(147+r*(64-r*(7+r*(20+9*r)))))));
 jet G=9+r*(20+r*(7-r*(64+r*(147+r*(156+r*(88+r*(32+4*r)))))));
 if(G.hi()<0 || (j*(1-B)*P-fw(u)*G*(1-M)).lo()>0)return 1;
 if((sq(u)-v*e).lo()>0||(v*e-sq(u)).lo()>0)return 1;
 if(v.lo()>0&&v.rad()<v.c*.2){jet ee=sq(u)/v;if(ee.rad()<e.rad())e=ee;}
 jet mu=hull(0,(frac(11,4)*u).hi());
 if(u.lo()>0&&u.rad()<u.c*.2){jet mm=j/cb(u);if(mm.rad()<mu.rad())mu=mm;}
 jet w=M*(1-B)/(1-M*B),ratio=(1-B)*(1-T)/(1-M*B),t7=sq(j)*powi(u,7);
 jet B0=frac(3,2),root=pw(B0,frac(1,7)), l=root*powi(v,5);
 jet Z=(B0-ratio-t7)/(B0*(1-ratio*M)-t7);
 jet z=pw(Z,frac(1,7)),y=r*z;
 jet a0=sq(e)/powi(root,6),eta0=a0*(1-Z)*(1-T*Z)/(z*(1-B0*M)*(1-t7/B0)),eta=eta0*sq(r);
 jet K=(1-B)*(1-M);
 auto [f,p]=valp(l,6);auto [g,o]=valp(y,6);auto [h,b]=valp(j,4);
 jet f1=f+eta*g+mu*(B+K*h),p1=p+eta*o+mu*(B+K*(h+b));
 jet chi=sq(v)*u/root;
 auto [a2,b2]=valp(chi,6,true);auto [a3,b3]=valp(z,6);auto [a4,b4]=valp(u,4,true);
 jet fr=a0*a2+eta0*a3+u+K*a4,pr=a0*b2+eta0*b3+u+K*(a4+b4);
 jet d4=1-w*(1-fw(r)),d2=1-w*(1-sq(r));
 jet H0=2*cb(1-r)*(1+r)*(d4-r*d2),lambda=((1-cb(r))*(r*p1+pr)-6*r*(f1-sq(r)*fr))/H0;
 jet aa=(lambda*(2*d4+4*d2)-p1)/3;
 jet beta=(sq(r)*(lambda*(d4+d2*sq(r))-fr)-aa*cb(r)-lambda*(d4+d2)+f1+aa)/sq(1-cb(r));
 jet alpha=aa-2*beta,E=lambda*(d4+d2*sq(r))-fr-alpha*r-beta*fw(r);
 if(verbose)printf("r %.10g w %.10g l %.10g z %.10g e %.10g mu %.10g fr %.10g pr %.10g f1 %.10g p1 %.10g lm %.9g alpha %.9g beta %.9g E %.9g\n",r.c,w.c,l.c,z.c,e.c,mu.c,fr.c,pr.c,f1.c,p1.c,lambda.c,alpha.c,beta.c,E.c);
 if(!pos0(lambda)||!pos0(alpha)||!pos0(E)||!pos0(beta))return -1;
 poly a=low(chi,6),b0=Qx(z,6),c=low(u,4);
 poly small=(a*b0*c)*poly{E,u,-lambda*d4,alpha*r,-lambda*d2*sq(r),0,beta*fw(r)}
  +poly{0,0,0,0,0,0,1}*(c*(a0*b0+eta0*a))
  +poly{0,0,0,0,0,K}*(a*b0);
 for(int k=0;k<4;k++){
   jet root=k<2?jet(1):r;
   for(int i=1;i<10;i++)small[i]=small[i]+root*small[i-1];
 }
 for(int k=0;k<10;k++){if(verbose)printf("lo%d %.9g\n",k,small[k].c);if(!pos0(small[k]))return -10-k;}
 poly bigpoly;bigpoly.n=22;
 jet h1=l+y+j,h2=l*h1+sq(y)+y*j+sq(j),h3=l*h2+cb(y)+y*j*(y+j)+cb(j);
 bigpoly[22]=beta;bigpoly[21]=beta*h1;bigpoly[20]=beta*h2-lambda*d2;
 bigpoly[19]=beta*h3-lambda*d2*h1+alpha;
 for(int k=0;k<4;k++){
  jet root=k<2?jet(1):r;
  for(int i=21;i>=19;i--)bigpoly[i]=bigpoly[i]+root*bigpoly[i+1];
 }
 jet u15=bigpoly[19],u16=bigpoly[20],u17=bigpoly[21];
 if(verbose)printf("hi %.9g %.9g %.9g\n",u15.c,u16.c,u17.c);
 if(!pos0(u15)||!pos0(u17)||!pos0(u15+u16)||!pos0(u17+u16)||!pos0(u15-r*u16))return -2;
 if(v.hi()<=0.01999&&lambda.hi()<6)return 1;
 poly q=Qx(l,6),s=Qx(y,6),h0=Qx(j,4);
 poly raw=(q*s*h0)*poly{sq(r)*E,r*u,-lambda*d4,alpha,-lambda*d2,0,beta}
  +poly{0,0,0,0,0,0,1}*(h0*(s+eta*q))
  +poly{0,0,0,0,0,mu*K}*(q*s);
 for(int k=0;k<2;k++)for(int i=1;i<=16;i++)raw[i]=raw[i]+raw[i-1];
 if(v.lo()>.5){ 
 jet q0=u15,q1=u16;
 for(int i=14;i>=10;--i){jet q2=raw[i+2]+r*(2*q0-r*q1);if(!pos0(q2))return -50-i;q1=q0;q0=q2;}
 return 1;
 }
 for(int k=12;k<=16;k++){if(verbose)printf("mid%d %.9g\n",k,raw[k].c);if(!pos0(raw[k]))return -20-k;}
 return 1;
}
long long vis=0, ok=0;
int md=0;
bool verify22(box b,int d){
 vis++;md=max(md,d);
 jet v=b.V(0),u=b.V(1),e=frac(103,100)*b.V(2);
 int k=0;try{k=goal(v,u,e);if(k>0){ok++;return true;}}catch(big&){}
 if(d>62){printf("fail %d %.12g %.12g %.12g rad %.3g %.3g %.3g\n",k,v.c,u.c,e.c,v.rad(),u.rad(),e.rad());
 verbose=1;try{printf("end %d\n",goal(v.c,u.c,e));}catch(big&){}
 return false;}
 double sc[3]={v.rad()*(v.lo()>.02?10:3),u.rad()*3,v.lo()>.02?0.:e.rad()};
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
int main(){return l22b::run();}
