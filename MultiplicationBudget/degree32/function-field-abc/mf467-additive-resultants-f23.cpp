#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using V = vector<int>;
constexpr int p=23, s=p*p, F=s*s;
uint16_t add2[s][s], mul2[s][s], neg2[s], iv2[s];
uint16_t lo[F],hi[F];
vector<V> scal;
int non2;
inline int A(int x,int y){return add2[lo[x]][lo[y]]+s*add2[hi[x]][hi[y]];}
inline int neg(int x){return neg2[lo[x]]+s*neg2[hi[x]];}
inline int S(int x,int y){return A(x,neg(y));}
inline int M(int x,int y){
 int a=lo[x],b=hi[x],c=lo[y],d=hi[y];
 int u=mul2[a][c],v=mul2[b][d],w=mul2[add2[a][b]][add2[c][d]];
 return add2[u][mul2[v][non2]]+s*add2[w][neg2[add2[u][v]]];
}
int pw(int x,int n){int b=1;for(;n;n>>=1,x=M(x,x))if(n&1)b=M(b,x);return b;}
int inv(int x){
 int a=lo[x],b=hi[x];
 int d=add2[mul2[a][a]][neg2[mul2[non2][mul2[b][b]]]];
 assert(d);
 return mul2[a][iv2[d]]+s*mul2[neg2[b]][iv2[d]];
}
void field_setup(){
 for(int x=0;x<s;x++){
  int a=x%p,b=x/p;neg2[x]=(p-a)%p+p*((p-b)%p);
  for(int y=0;y<s;y++){
   int c=y%p,d=y/p;
   add2[x][y]=(a+c)%p+p*((b+d)%p);
   mul2[x][y]=(a*c+p*p-b*d)%p+p*((a*d+b*c)%p);
  }
 }
 for(int i=0;i<F;i++)lo[i]=i%s,hi[i]=i/s;
 for(int x=1;x<s;x++)for(int y=1;y<s;y++)if(mul2[x][y]==1){iv2[x]=y;break;}
 for(int x=2;x<s;x++)if(pw(x,(s-1)/2)==p-1){non2=x;break;}
 assert(non2);
 assert(pw(s,s)==neg(s));
 scal.resize(p,V(F));
 for(int a=0;a<p;a++)for(int x=0;x<F;x++)scal[a][x]=mul2[a][lo[x]]+s*mul2[a][hi[x]];
}
void trim(V& a){while(a.size()&&a.back()==0)a.pop_back();}
int res(V f,V g){
 int z=1;
 while(g.size()>1){
  int m=f.size()-1,n=g.size()-1;
  if(m<n){if((m*n)&1)z=neg(z);swap(f,g);continue;}
  int lc=g.back(),ic=inv(lc);
  for(int i=m;i>=n;i--){
   if(!f[i])continue;
   int c=M(f[i],ic);
   for(int j=0;j<n;j++)f[i-n+j]=S(f[i-n+j],M(c,g[j]));
  }
  f.resize(n);trim(f);if(f.empty())return 0;
  int d=f.size()-1;
  if((m*n)&1)z=neg(z);
  z=M(z,pw(lc,m-d));swap(f,g);
 }
 return M(z,pw(g[0],f.size()-1));
}
int fixed_res(V f,V g){
 const int m=f.size()-1,n=g.size()-1;
 trim(f);trim(g);if(f.empty()||g.empty())return 0;
 int df=m-int(f.size())+1,dg=n-int(g.size())+1;
 if(df&&dg)return 0;
 int k=1;
 if(df){k=pw(g.back(),df);if((df*n)&1)k=neg(k);}
 if(dg)k=pw(f.back(),dg);
 return M(k,res(f,g));
}
int horner(const V&f,int x){int y=0;for(auto i=f.rbegin();i!=f.rend();++i)y=A(M(y,x),*i);return y;}
vector<V> itp(const V&xs,const vector<V>&ys){
 V basis{1}; vector<V> out(ys.size(),V{0});
 for(unsigned j=0;j<xs.size();j++){
  int x=xs[j];int k=inv(horner(basis,x));
  for(unsigned h=0;h<ys.size();h++){
   int d=M(S(ys[h][j],horner(out[h],x)),k);
   out[h].resize(basis.size());
   if(d)for(unsigned m=0;m<basis.size();m++)out[h][m]=A(out[h][m],M(d,basis[m]));
  }
  basis.push_back(0);
  for(int i=basis.size()-1;i>=0;i--)basis[i]=S(i?basis[i-1]:0,M(x,basis[i]));
 }
 return out;
}
struct Data{int db,dr;vector<vector<pair<int,int>>> f;};
int main(){
 field_setup();
 int n;cin>>n;assert(n>=3);
 vector<Data> a;
 for(int i=0;i<n;i++){
  int k,B,R;cin>>k>>B>>R;
  Data d{B,R,vector<vector<pair<int,int>>>(B+1)};
  for(int j=0;j<k;j++){
   int u,v,c;cin>>u>>v>>c;
   d.f[u].push_back({v,c});
  }
  a.push_back(move(d));
 }
 int maxr=0,D=0;
 for(auto&d:a){
  maxr=max(maxr,d.dr);
  D=max(D,a[0].db*d.dr+d.db*a[0].dr);
 }
 int blocks=D/s+1;assert(blocks<s);
 cerr<<"467 projected resultant degree bound "<<D<<"; "<<blocks<<" additive cosets\n";
 vector<vector<V>> tab(n-1,vector<V>(s,V(blocks)));
 V L(blocks);
 auto run=[&](int x){
  V powers(maxr+1,1);
  for(int j=1;j<=maxr;j++)powers[j]=M(powers[j-1],x);
  vector<V> f;
  for(auto&d:a){
   V v(d.db+1);
   for(int j=0;j<=d.db;j++){
    int z=0;
    for(auto [k,c]:d.f[j])z=A(z,scal[c][powers[k]]);
    v[j]=z;
   }
   f.push_back(move(v));
  }
  V Y;
  for(int j=1;j<n;j++)Y.push_back(fixed_res(f[0],f[j]));
  return Y;
 };
 for(int h=0;h<blocks;h++){
  V xs(s);vector<V> ys(n-1,V(s));
  for(int j=0;j<s;j++){
   xs[j]=h*s+j;
   V y=run(xs[j]);
   for(int k=0;k<n-1;k++)ys[k][j]=y[k];
  }
  const auto z=itp(xs,ys);
  for(int k=0;k<n-1;k++)for(int j=0;j<s;j++)tab[k][j][h]=z[k][j];
  L[h]=neg(scal[2][h*s]);
  if(h%8==0)cerr<<"467 interpolated additive coset "<<h<<"/"<<blocks<<"\n";
 }
 vector<V> res0;
 for(auto&dat:tab){
  auto Y=itp(L,dat);
  V Ans(blocks*s,0);
  V c{1};
  for(int j=0;j<blocks;j++){
   for(int h=0;h<=j;h++)if(c[h])for(int k=0;k<s;k++)if(Y[k][j]){
    int q=h*s+j-h+k;assert(q<int(Ans.size()));
    Ans[q]=A(Ans[q],scal[c[h]][Y[k][j]]);
   }
   V nc(c.size()+1);
   for(unsigned h=0;h<c.size();h++){
    nc[h]=(nc[h]+p-c[h])%p;
    nc[h+1]=(nc[h+1]+c[h])%p;
   }
   c.swap(nc);
  }
  trim(Ans);
  assert(Ans.size()<=unsigned(D+1));
  for(int k:Ans)assert(k<p);
  res0.push_back(move(Ans));
 }
 for(int j:{blocks*s+1,blocks*s+110,blocks*s+400, F-1}){
  auto Y=run(j);
  for(int k=0;k<n-1;k++)assert(horner(res0[k],j)==Y[k]);
 }
 for(auto&v:res0){for(int x:v)cout<<x<<" ";cout<<"\n";}
 cerr<<"467 extra points matched; all coefficients descend to F23\n";
}
