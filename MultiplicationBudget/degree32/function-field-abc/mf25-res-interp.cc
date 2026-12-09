#include <iostream>
#include <vector>
#include <cassert>
using namespace std;
constexpr int P=65537;
using V=vector<int>;
int mod(long long a){ a%=P; return a<0?a+P:a;}
int mul(int a,int b){return (1LL*a*b)%P;}
int pw(int a,int n){int t=1; while(n){if(n&1)t=mul(t,a);a=mul(a,a);n>>=1;}return t;}
int ev(const V &a,int x){int y=0;for(auto i=a.rbegin();i!=a.rend();++i)y=mod(mul(y,x)+*i);return y;}
void trim(V& a){while(!a.empty()&&!a.back())a.pop_back();}
int res(V a,V b){
 int z=1;
 while(!b.empty()){
  int m=(int)a.size()-1,n=(int)b.size()-1;
  if(n==0)return mul(z,pw(b[0],m));
  if(m<n){if((m*n)&1)z=mod(-z);a.swap(b);continue;}
  int bi=pw(b.back(),P-2);
  for(int i=m;i>=n;--i){
   int c=mul(a[i],bi); if(!c)continue;
   for(int j=0;j<=n;++j)a[i-n+j]=mod(a[i-n+j]-mul(c,b[j]));
  }
  trim(a); if(a.empty())return 0;
  if((m*n)&1)z=mod(-z);
  z=mul(z,pw(b.back(),m-((int)a.size()-1)));
  a.swap(b);
 }
 return 0;
}
int main(){
 assert(res({2,0,1},{3,1})==11);
 assert(res({1,1},{2,1})==1);
 assert(res({2,1},{1,1})==P-1);
 int m,u,n,v; cin>>m>>u>>n>>v;
 vector<V> A(m+1,V(u+1)),B(n+1,V(v+1));
 for(auto& w:A)for(auto& j:w)cin>>j;
 for(auto& w:B)for(auto& j:w)cin>>j;
 auto eval=[&](int x){
  V a(m+1),b(n+1);
  for(int i=0;i<=m;++i)a[i]=ev(A[i],x);
  for(int i=0;i<=n;++i)b[i]=ev(B[i],x);
  if(!a.back()||!b.back())return -1;
  return res(a,b);
 };
 const int N=m*v+n*u;
 V f,basis{1};int j=0,x=0;
 for(;j<=N && x<P;++x){
  int y=eval(x); if(y<0)continue;
  int invarg=ev(basis,x);assert(invarg);
  int c=mul(mod(y-ev(f,x)),pw(invarg,P-2));
  f.resize(j+1);
  for(int i=0;i<=j;++i)f[i]=mod(f[i]+mul(c,basis[i]));
  basis.push_back(0);
  for(int i=j+1;i>0;--i)basis[i]=mod(basis[i-1]-mul(x,basis[i]));
  basis[0]=mod(-mul(x,basis[0]));
  ++j;
 }
 assert(j==N+1);
 for(int j=0;j<16;){assert(x<P);int y=eval(x);if(y>=0){assert(ev(f,x)==y);++j;}++x;}
 trim(f);
 cerr<<"interpolation nodes "<<N+1<<"; result degree "<<f.size()-1<<"; 16 extra matches\n";
 for(auto i:f)cout<<i<<' ';cout<<'\n';
}
