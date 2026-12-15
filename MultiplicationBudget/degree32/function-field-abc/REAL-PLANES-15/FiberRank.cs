// Exact first two determinant derivatives on a weighted projective plane.
// Compile with the PowerShell Add-Type command in verify-fiber.ps1.
using System;
using System.IO;
using System.Threading.Tasks;
using System.Diagnostics;

public class FiberRank {
 const int P=998244353, N=27, M=N*N, Grid=512;
 static int Mod(long x) { int r=(int)(x%P); return r<0?r+P:r; }
 static int Mul(int a,int b) { return Mod((long)a*b); }
 static int Diff(int a,int b) { return a>=b?a-b:a-b+P; }
 static int Add(int a,int b) { return a+b<P?a+b:a+b-P; }
 static int Power(int a,int d) {
    int r=1;
    while(d>0){ if((d&1)>0) r=Mul(r,a); d>>=1; a=Mul(a,a); }
    return r;
 }
 static int Inv(int a) {
    if(a==0) throw new Exception("singular evaluation");
    return Power(a,P-2);
 }
 static int[] Read(TextReader input) { return Array.ConvertAll(input.ReadLine().Split(' '), int.Parse); }
 int[] weight=new int[N*3], ca=new int[N*3], cb=new int[N*3], cc=new int[N*3];
 int[] left,right,cell,mono,scalar;
 string key;
 int degree;
 FiberRank(TextReader input) {
    var row=input.ReadLine().Split(' ');
    key=row[0]; degree=int.Parse(row[1]);
    for(int i=0;i<3*N;i++){
        var a=Read(input); weight[i]=a[0]; ca[i]=a[1];cb[i]=a[2];cc[i]=a[3];
    }
    int[] size=Read(input);
    left=new int[size[0]+28];right=new int[left.Length];
    cell=new int[size[1]];mono=new int[cell.Length];scalar=new int[cell.Length];
    for(int i=28;i<left.Length;i++){
        var a=Read(input); left[i]=a[0];right[i]=a[1];
    }
    long norm=0;
    for(int i=0;i<cell.Length;i++){
        var a=Read(input);cell[i]=a[0];mono[i]=a[1];scalar[i]=a[2];
        norm+=Math.Abs(a[2]);
    }
    if(norm>1000000000) throw new Exception("coefficient bound");
 }
 // Returns det(A), mutates A and computes its inverse.
 static int Invert(int[] a,int[] inverse) {
    int det=1;
    Array.Clear(inverse,0,M);
    for(int i=0;i<N;i++) inverse[i*N+i]=1;
    for(int k=0;k<N;k++){
        int row=k*N;
        if(a[row+k]==0){
            int j=k+1;
            while(j<N && a[j*N+k]==0)j++;
            if(j==N)throw new Exception("singular grid");
            for(int l=0;l<N;l++){
                int h=a[row+l];a[row+l]=a[j*N+l];a[j*N+l]=h;
                h=inverse[row+l];inverse[row+l]=inverse[j*N+l];inverse[j*N+l]=h;
            }
            det=Diff(0,det);
        }
        int d=a[row+k];det=Mul(det,d);int q=Inv(d);
        for(int l=k;l<N;l++)a[row+l]=Mul(a[row+l],q);
        for(int l=0;l<N;l++)inverse[row+l]=Mul(inverse[row+l],q);
        for(int i=0;i<M;i+=N){
            int f=a[i+k];
            if(i==row||f==0)continue;
            for(int l=k;l<N;l++)a[i+l]=Diff(a[i+l],Mul(f,a[row+l]));
            for(int l=0;l<N;l++)inverse[i+l]=Diff(inverse[i+l],Mul(f,inverse[row+l]));
        }
    }
    return det;
 }
 static int Dot(int[] a,int i,int[] b,int j,int step) {
    long r=0;
    for(int z=0;z<N;z++){
        r+=(long)a[i+z]*b[j+z*step];
        if(z==8||z==17)r%=P;
    }
    return Mod(r);
 }
 sealed class Space {
    public int[] x=new int[N*3], a=new int[M],inv=new int[M],t=new int[M],prod=new int[M];
    public int[] val,dx,dy,d2;
    public long[] sum=new long[M];
    public Space(int n){ val=new int[n];dx=new int[n];dy=new int[n];d2=new int[n]; }
 }
 void matrix(Space s,int[] f,int[] dest) {
    var sum=s.sum;
    Array.Clear(sum,0,M);
    for(int i=0;i<cell.Length;i++)sum[cell[i]]+=(long)scalar[i]*f[mono[i]];
    for(int i=0;i<M;i++)dest[i]=Mod(sum[i]);
 }
 static int Trace(int[] b,int[] d) {
    int z=0;
    for(int i=0;i<N;i++) z=Add(z,Dot(b,i*N,d,i,N));
    return z;
 }
 // J = det A, D_e = (adj(A)e).grad. u=A^-1 e, B=A^-1 A_u.
 // D_e J = J^2 tr B.
 // D_e^2 J = J^3 (2 tr(B)^2 - tr(B^2) + tr(A^-1 (A_uu - A_(Bu)))).
 void jet(Space s, int z, int y, int[][] data, int pos) {
    int[] x=s.x,f=s.val,g=s.dx,h=s.dy,k=s.d2;
    for(int i=0;i<N*3;i++) x[i]=Mod((long)ca[i]*Power(z,weight[i])+(long)cb[i]*Power(y,weight[i])+cc[i]);
    f[0]=1;
    for(int i=0;i<N;i++) f[i+1]=x[i];
    for(int i=28;i<f.Length;i++)f[i]=Mul(f[left[i]],f[right[i]]);
    matrix(s,f,s.a);
    int det=Invert(s.a,s.inv);
    for(int i=0;i<N;i++){
        g[i+1]=Dot(s.inv,i*N,x,N,1);
        h[i+1]=Dot(s.inv,i*N,x,N*2,1);
    }
    for(int i=28;i<f.Length;i++){
        int l=left[i],r=right[i];
        g[i]=Mod((long)f[l]*g[r]+(long)g[l]*f[r]);
        h[i]=Mod((long)f[l]*h[r]+(long)h[l]*f[r]);
    }
    matrix(s,g,s.t);
    int t1=Trace(s.inv,s.t);
    matrix(s,h,s.t);
    for(int i=0;i<N;i++)
    for(int j=0;j<N;j++) s.prod[i*N+j]=Dot(s.inv,i*N,s.t,j,N);
    for(int i=0;i<N;i++)k[i+1]=Diff(0,Dot(s.prod,i*N,h,1,1));
    for(int i=28;i<f.Length;i++){
        int l=left[i],r=right[i];
        k[i]=Mod((long)f[l]*k[r]+(long)k[l]*f[r]+2L*h[l]*h[r]);
    }
    matrix(s,k,s.t);
    int tr=0;
    for(int i=0;i<N;i++)tr=Add(tr,s.prod[i*N+i]);
    int t2=Mod(2L*tr*tr-Trace(s.prod,s.prod)+Trace(s.inv,s.t));
    int square=Mul(det,det);
    data[0][pos]=det;data[1][pos]=Mul(square,t1);data[2][pos]=Mul(Mul(square,det),t2);
 }
 static void Ntt(int[] v,bool inverse){
    int n=v.Length;
    for(int i=1,j=0;i<n;i++){
        int bit=n>>1;
        for(;(bit&j)>0;bit>>=1)j^=bit;
        j^=bit;
        if(i<j){int t=v[i];v[i]=v[j];v[j]=t;}
    }
    for(int size=2;size<=n;size<<=1){
        int step=Power(3,(P-1)/size);
        if(inverse) step=Inv(step);
        for(int i=0;i<n;i+=size){
            int w=1;
            for(int j=i;j<i+size/2;j++){
                int a=v[j], b=Mul(w,v[j+size/2]);
                v[j]=Add(a,b);v[j+size/2]=Diff(a,b);
                w=Mul(step,w);
            }
        }
    }
    if(inverse){int q=Inv(n);for(int i=0;i<n;i++)v[i]=Mul(v[i],q);}
 }
 int[][][] coefficients(ParallelOptions opt){
    int[][] vals=new int[][]{new int[Grid*Grid],new int[Grid*Grid],new int[Grid*Grid]};
    int root=Power(3,(P-1)/Grid);
    Parallel.For(0,Grid,opt,i=>{
        var space=new Space(left.Length);
        int z=Power(root,i),y=1;
        for(int j=0;j<Grid;j++){
            jet(space,z,y,vals,i*Grid+j);y=Mul(y,root);
        }
    });
    var result=new int[3][][];
    for(int a=0;a<3;a++){
        int[] v=new int[Grid],b=vals[a];
        int d=(a+1)*degree;
        result[a]=new int[d+1][];
        for(int i=0;i<Grid;i++){
            Array.Copy(b,i*Grid,v,0,Grid); Ntt(v,true);
            Array.Copy(v,0,b,i*Grid,Grid);
        }
        for(int j=0;j<Grid;j++){
            for(int i=0;i<Grid;i++)v[i]=b[i*Grid+j];
            Ntt(v,true);
            for(int i=Math.Max(0,d-j+1);i<Grid;i++)if(v[i]!=0)throw new Exception("weight bound");
            if(j<=d){result[a][j]=new int[d-j+1];Array.Copy(v,result[a][j],d-j+1);}
        }
        if(result[a][d][0]==0) throw new Exception("projection center");
    }
    return result;
 }
 static int Resultant(int[] f,int[] g){
    int m=f.Length-1,n=g.Length-1;
    int r=1;
    while(n>0){
        if((m*n&1)!=0) r=Diff(0,r);
        int w=g[n];
        if(m>=n){
            int inv=Inv(w);
            for(int k=m;k>=n;k--){
                int q=Mul(f[k],inv);
                if(q!=0) for(int j=0;j<n;j++) f[k-n+j]=Diff(f[k-n+j],Mul(q,g[j]));
            }
        }
        int l=Math.Min(m,n-1);
        while(l>=0 && f[l]==0) l--;
        if(l<0)return -n;
        r=Mul(r,Power(w,m-l));
        m=n;n=l;
        int[] tmp=f; f=g;g=tmp;
    }
    return Mul(r,Power(g[0],m));
 }
 int[] eliminate(int[][] a,int[][] b, ParallelOptions opt){
    const int block=2048;
    int bound=(a.Length-1)*(b.Length-1);
    int n=block;
    while(n<=bound) n<<=1;
    int step=Power(3,(P-1)/n);
    int[] res=new int[n];
    int[][] tab=new int[a.Length+b.Length][];
    for(int i=0;i<tab.Length;i++) tab[i]=new int[block];
    int jump=n/block;
    for(int t=0;t<jump;t++){
        int scale=Power(step,t);
        Parallel.For(0,tab.Length,opt,i=>{
            int[] source=i<a.Length?a[i]:b[i-a.Length];
            int w=1;
            for(int j=0;j<source.Length;j++){
                tab[i][j]=Mul(source[j],w);w=Mul(w,scale);
            }
            Array.Clear(tab[i],source.Length,block-source.Length);
            Ntt(tab[i],false);
        });
        Parallel.For(0,block,opt,i=>{
            int[] f=new int[a.Length],g=new int[b.Length];
            for(int j=0;j<f.Length;j++) f[j]=tab[j][i];
            for(int j=0;j<g.Length;j++) g[j]=tab[j+a.Length][i];
            res[t+i*jump]=Math.Max(0,Resultant(f,g));
        });
    }
    Ntt(res,true);
    if(res[bound]==0)throw new Exception("projection boundary");
    for(int i=bound+1;i<n;i++)if(res[i]!=0)throw new Exception("resultant degree");
    Array.Resize(ref res,bound+1);
    return res;
 }
 public static void Verify(string text,int cores){
    var opt=new ParallelOptions(){MaxDegreeOfParallelism=cores};
    using(var input=new StringReader(text)){
        foreach(char key in "ABC"){
            FiberRank z=new FiberRank(input);
            if(key.ToString()!=z.key)throw new Exception("missing chart");
            var time=Stopwatch.StartNew();
            Console.WriteLine(z.key+" weighted degree "+z.degree);
            int[][][] v=z.coefficients(opt);
            Console.WriteLine("determinant derivatives checked at "+time.Elapsed);
            var r1=z.eliminate(v[0],v[1],opt);
            Console.WriteLine("first resultant "+(r1.Length-1)+" leading "+r1[r1.Length-1]+" at "+time.Elapsed);
            var r2=z.eliminate(v[0],v[2],opt);
            Console.WriteLine("second resultant "+(r2.Length-1)+" leading "+r2[r2.Length-1]+" at "+time.Elapsed);
            int r=Resultant(r1,r2);
            int expected=key=='A'?-3330:key=='B'?139342850:-32;
            if(r!=expected)throw new Exception("unexpected iterated resultant or gcd degree");
            Console.WriteLine(z.key+" gcd degree "+Math.Max(0,-r)+" at "+time.Elapsed);
        }
    }
 }
}
