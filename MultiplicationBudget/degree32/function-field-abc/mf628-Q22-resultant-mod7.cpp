#include <iostream>
#include <vector>
#include <array>
#include <cassert>
#include <algorithm>
using namespace std;
constexpr int Q=16807,B=16806;
int E[2*B],L[Q],Z[B],neg[Q], digits[Q][5];
int direct_add(int a,int b){int res=0,s=1;for(int i=0;i<5;i++,s*=7)res+=s*((digits[a][i]+digits[b][i])%7); return res;}
int direct_mul(int a,int b){
 int h[9]={};for(int i=0;i<5;i++)for(int j=0;j<5;j++) h[i+j]+=digits[a][i]*digits[b][j];
 for(int j=8;j>=5;j--){h[j-4]-=h[j];h[j-5]-=3*h[j];}
 int res=0,s=1;for(int i=0;i<5;i++,s*=7)res+=s*((h[i]%7+7)%7);return res;
}
void init(){
 for(int a=0;a<Q;a++){int x=a;for(int i=0;i<5;i++){digits[a][i]=x%7;x/=7;}}
 for(int g=2;g<Q;g++){
  int a=1, i=0;
  do{E[i++]=a;a=direct_mul(a,g);}while(a!=1);
  if(i==B)break;
 }
 fill(L,L+Q,-1);
 for(int j=0;j<B;j++){assert(L[E[j]]<0);L[E[j]]=j;E[j+B]=E[j];}
 for(int a=1;a<Q;a++)assert(L[a]>=0);
 for(int j=0;j<B;j++)Z[j]=direct_add(1,E[j]);
 for(int a=1;a<Q;a++)neg[a]=E[L[a]+L[6]];
}
inline int add(int a,int b){if(!a)return b;if(!b)return a;int k=L[b]-L[a];if(k<0)k+=B;int c=Z[k];return c?E[L[c]+L[a]]:0;}
inline int mul(int a,int b){return a&&b?E[L[a]+L[b]]:0;}
inline int sub(int a,int b){return add(a,neg[b]);}
inline int divf(int a,int b){assert(b);return a?E[L[a]+B-L[b]]:0;}
inline int pw(int a,int n){return !n?1:!a?0:E[(L[a]*n)%B];}
using Poly=vector<int>;
void trim(Poly& a){while(!a.empty()&&!a.back())a.pop_back();}
int res(Poly f,Poly g){
 trim(f);trim(g);if(g.empty())return 0;
 int v=1;
 for(;;){
  int m=(int)f.size()-1,n=(int)g.size()-1;
  if(n==0)return mul(v,pw(g[0],m));
  if((m*n)&1)v=neg[v];
  int b=g.back();
  for(int j=m;j>=n;j--){
   int t=divf(f[j],b);
   for(int i=0;t&&i<=n;i++)f[j-n+i]=sub(f[j-n+i],mul(t,g[i]));
  }
  trim(f);if(f.empty())return 0;
  int k=(int)f.size()-1;
  v=mul(v,pw(b,m-k)); swap(f,g);
 }
}
Poly eval2(const vector<Poly>& f,int s){
 Poly y;for(const auto&a:f){int t=0;for(auto i=a.rbegin();i!=a.rend();i++)t=add(mul(t,s),*i);y.push_back(t);}return y;
}
Poly readpoly(int n){Poly a(n);for(int&z:a)cin>>z;return a;}
vector<Poly> read2(){int m,d;cin>>m>>d;vector<Poly>a;for(int j=0;j<=m;j++)a.push_back(readpoly(d+1));return a;}
int ev(const Poly& a,int x){int u=0;for(auto i=a.rbegin();i!=a.rend();i++)u=add(mul(u,x),*i);return u;}
int main(){
 init();int cap;cin>>cap;assert(cap+20<Q);auto f=read2();
 for(const auto&a:f)for(int v:a)assert(0<=v&&v<7);
 for(int k=0;k<2;k++){
  auto g=read2();Poly y(cap+1);
  for(int i=0;i<=cap;i++)y[i]=res(eval2(f,i),eval2(g,i));
  // Newton divided differences.
  for(int j=1;j<=cap;j++)for(int i=cap;i>=j;i--)y[i]=divf(sub(y[i],y[i-1]),sub(i,i-j));
  Poly h(1,y.back());
  for(int j=cap-1;j>=0;j--){
   Poly a(h.size()+1);for(size_t i=0;i<h.size();i++){a[i]=sub(a[i],mul(j,h[i]));a[i+1]=add(a[i+1],h[i]);}
   a[0]=add(a[0],y[j]);h.swap(a);
  }
  trim(h);
  for(int i=cap+1;i<=cap+20;i++)assert(ev(h,i)==res(eval2(f,i),eval2(g,i)));
  for(int b:h)assert(0<=b&&b<7);
  cout<<(int)h.size()-1<<'\n';for(int b:h)cout<<b<<' ';cout<<'\n';
 }
}
