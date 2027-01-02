# 一般线性参数的压缩，先将整系数支撑截止在原簇维数

沿 [J640](../JetCriteria/640-smooth-all.zh.md) 设原簇 $S$ 光滑连通复射影、$d=\dim S\ge1$，
$$
 X=S\times\mathbf P^d,\quad D=2d,\quad
 A=H\boxtimes\mathcal O(1),\quad E=T_X\otimes A^a,\quad
 A'=A^{Da+1}.
$$
$H$ 很丰沛，$a$ 充分大。令 $h,z$ 为两边的超面类。$V_\infty=H^0(X,E\oplus A')$，选取其中一般的 $N$ 维空间 $V$，写截面为 $(s,t)$。这批 $N$ 表向量空间维数，区别于 401–407 的记号。

记
$$
   G=\{(x,[s,t]):s(x)=0\}=\mathbf P_X K,\qquad
   K=\ker(V\otimes\mathcal O_X\to E),\qquad
   \xi=c_1(\mathcal O_G(1)).
$$
这里 $N\ge 3D+d$，可令评价处处满，$\operatorname{rk}K=N-D>D$。按配合的射影丛公式，在任意光滑复拟射影 $R$ 附乘后有整系数环同态
$$
     \Psi:\mathrm{CH}^*(G\times R)\to\mathrm{CH}^*(S\times R),
                       \qquad \xi\mapsto0,\quad z\mapsto-h .
\tag{1}
$$
两张射影丛关系的常数项按所写替换都为零。

**支撑截止。** 设一份整 Chow 类支撑在 $B\times R$，$B\subset G$ 闭、$\operatorname{codim}_G B>d$，则它的 (1) 读数为零。这里的截止是 $d$，可比 [J635](../JetCriteria/635-smooth-constant.zh.md) 在 $X$ 上的直接应用少一半。

对每个正整数 $b$，由 $H^b$ 的一般 $d+1$ 枚截面给图
$$
                   \sigma:S\to X,\qquad \sigma^*z=b h .
$$
可取图使得 $B$ 在 $\mathbf P_S(\sigma^*K)$ 中的限制仍余维大于 $d$。在无基点截面组的开部参数 $T$ 上，总评价 $S\times T\to X$ 光滑满。光滑由固定点处各截面的值可独立指定；满性也由 $\mathrm{PGL}_{d+1}$ 作用立即得出。因此换底后的余维相同，再按一般纤维维数即得断言。

然后对 $\sigma^*K$ 用足够高的 $H^v$ 扭转，以一般处处非零截面给第二张图，到 $G$ 合成后的映射 $u$ 满足
$$
                         u^*z=b h,\qquad u^*\xi=v h .
$$
按 J635 第一节计数，可以同时让图完全避开 $B$，因为此时在 $S$ 上取截面。故给定类沿图的整读数为零。

把原类写成 $z,\xi$ 的多项式，系数在 $\mathrm{CH}^*(S\times R)$。对每个 $b$，上述等式在所有充分大 $v$ 成立。先按 $v$ 作连续前向差分倒退到 $v=0$，再按 $b$ 倒退到 $b=-1$，即得 (1) 为零。递推的首系数始终是整单位，保留全部挠元。
