#include <iostream>
#include <vector>
#include <string>
#include <sstream>
using namespace std;
using V=vector<int>;
void tr(V&s){while(s.size()&&!s.back())s.pop_back();}
int inv(int a){int i=1;while((a*i)%23!=1)++i;return i;}
V gg(V a,V b){while(b.size()){int v=inv(b.back());while(a.size()>=b.size()){int sh=a.size()-b.size(),r=(a.back()*v)%23;for(unsigned j=0;j<b.size();j++)a[sh+j]=(a[sh+j]+529-r*b[j])%23;tr(a);}swap(a,b);}if(a.size()){int v=inv(a.back());for(auto &i:a)i=i*v%23;}return a;}
V div_exact(V a,const V&b){V q(a.size()>=b.size()?a.size()-b.size()+1:0,0); int v=inv(b.back()); while(a.size()>=b.size()){int sh=a.size()-b.size(),r=a.back()*v%23;q[sh]=r;for(unsigned i=0;i<b.size();i++)a[sh+i]=(a[sh+i]+529-r*b[i])%23;tr(a);}if(a.size())abort();tr(q);return q;}
V prod(const V&a,const V&b){V c(a.size()+b.size()-1);for(unsigned i=0;i<a.size();i++)for(unsigned j=0;j<b.size();j++)c[i+j]=(c[i+j]+a[i]*b[j])%23;return c;}
V rad(V f){if(f.size()<2)return {1};V df(f.size()-1);for(unsigned j=1;j<f.size();j++)df[j-1]=(j*f[j])%23;tr(df);
 V c=gg(f,df), w=div_exact(f,c), out={1};
 while(w.size()>1){V y=gg(w,c),z=div_exact(w,y);out=prod(out,z);w=y;c=div_exact(c,y);}
 if(c.size()>1){V z;for(unsigned j=0;j<c.size();j++){if(j%23==0)z.push_back(c[j]);else if(c[j])abort();}out=prod(out,rad(z));}
 return out;}
V get(){string s;getline(cin,s);istringstream in(s);V v;int x;while(in>>x)v.push_back(x);return v;}
int main(int argc,char**argv){V A=get(),B=get();auto G=argc>1?rad(A):gg(A,B);cerr<<A.size()-1<<" "<<(B.empty()? -1 : int(B.size())-1)<<" "<<G.size()-1<<"\n";for(auto x:G)cout<<x<<" ";cout<<"\n";}
