#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int P=23, FF=23*23*23;
using V=vector<int>;
int a[FF],b[FF],c[FF],iv[FF];
inline int pack(int x,int y,int z){return (x%P)+(y%P)*P+(z%P)*P*P;}
inline int plus0(int x,int y){return pack(a[x]+a[y],b[x]+b[y],c[x]+c[y]);}
inline int sub0(int x,int y){return pack(a[x]+P-a[y],b[x]+P-b[y],c[x]+P-c[y]);}
inline int mul(int x,int y){
 int u=b[x]*c[y]+c[x]*b[y], v=c[x]*c[y];
 // U^3=U+4, U^4=U^2+4U
 return pack(a[x]*a[y]+4*u, a[x]*b[y]+b[x]*a[y]+u+4*v,
 a[x]*c[y]+b[x]*b[y]+c[x]*a[y]+v);
}
int power(int x,int n){int y=1;for(;n;n>>=1,x=mul(x,x))if(n&1)y=mul(x,y);return y;}
int horner(const V&f,int x){int y=0;for(auto i=f.rbegin();i!=f.rend();++i)y=plus0(mul(y,x),*i);return y;}
void trim(V&f){while(f.size()&&f.back()==0)f.pop_back();}
int res(V f,V g){
 int z=1;
 while(g.size()>1){
  int m=f.size()-1,n=g.size()-1;
  if(m<n){if((m*n)&1)z=sub0(0,z); swap(f,g);continue;}
  int lc=g.back(), ic=iv[lc];
  for(int i=m;i>=n;--i){
   if(!f[i])continue;
   int k=mul(f[i],ic);
   for(int j=0;j<n;++j)f[i-n+j]=sub0(f[i-n+j],mul(k,g[j]));
  }
  f.resize(n);trim(f);
  if(f.empty())return 0;
  int r=f.size()-1;
  if((m*n)&1) z=sub0(0,z);
  z=mul(z,power(lc,m-r));
  swap(f,g);
 }
 return mul(z,power(g[0],f.size()-1));
}
struct Data {int db,dr; vector<V> f;};
int main(int argc,char**argv){
 for(int t=0;t<FF;++t){a[t]=t%P;b[t]=(t/P)%P;c[t]=t/(P*P);}
 for(int x=0;x<P;x++)assert((x*x*x-x+P*2-4)%P);
 for(int t=1;t<FF;++t){iv[t]=power(t,FF-2);assert(mul(t,iv[t])==1);}
 bool rev=argc>1;
 vector<Data> S;
 for(int k=0;k<3;k++){
  int cnt,db,dr;cin>>cnt>>db>>dr;
  if(rev)swap(db,dr);
  Data d{db,dr,vector<V>(db+1,V(dr+1,0))};
  for(int j=0;j<cnt;j++){int x,y,v;cin>>x>>y>>v;if(rev)swap(x,y);d.f[x][y]=v;}
  S.push_back(move(d));
 }
 int D=max(S[0].db*S[1].dr+S[1].db*S[0].dr,S[0].db*S[2].dr+S[2].db*S[0].dr);
 V w{1}; array<V,2> G{V{0},V{0}};
 int nodes=0,checks=0;
 for(int x=0;x<FF&&checks<20;++x){
  array<V,3> f;
  for(int j=0;j<3;j++)if(horner(S[j].f.back(),x)){
   for(auto& ff:S[j].f)f[j].push_back(horner(ff,x));
  }
  if(f[0].empty()||f[1].empty()||f[2].empty())continue;
  array<int,2> y{res(f[0],f[1]),res(f[0],f[2])};
  if(nodes>D){assert(y[0]==horner(G[0],x)&&y[1]==horner(G[1],x));++checks;continue;}
  int den=horner(w,x);
  assert(den);
  for(int j=0;j<2;j++){
   int factor=mul(sub0(y[j],horner(G[j],x)),iv[den]);
   G[j].resize(w.size());
   if(factor)for(unsigned k=0;k<w.size();k++)G[j][k]=plus0(G[j][k],mul(factor,w[k]));
  }
  w.push_back(0);
  for(int k=(int)w.size()-1;k>=0;k--)w[k]=sub0(k?w[k-1]:0,mul(x,w[k]));
  ++nodes;
 }
 assert(nodes==D+1&&checks==20);
 cerr<<"projection bound "<<D<<" exact interpolation nodes "<<nodes<<" extra checks "<<checks<<"\n";
 for(auto&v:G){trim(v);assert(!v.empty());for(int t:v){assert(t<P);cout<<t<<" ";}cout<<"\n";}
}
