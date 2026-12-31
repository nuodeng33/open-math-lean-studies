# 一张图像同时给出二十一个方向，所有素数处均不劈开

**手证。** [上一页](./09-k3-one-support.md)中的支撑可改成下述具体完全交。它有三处加强。投影在函数域层次只增加两个独立变量。全部素数的 Brauer 输入同时保留。给定一次极化后，整上同调模代数循环群的全部挠都由这张支撑产生。

## 一　构造

取皮卡数一的复 K3 曲面 $S$，原始丰沛极化 $h$，$p$ 为任一点。在 $X=S\times(\mathbb P^1)^4$ 上仍把四条射影直线的点类写作 $a,b,c,w$。对任意整数 $q\ge1$，令
$$
\begin{aligned}
 H&=2q h+a+b+q(c+w), \qquad K=a+b+q(c+w),\\
 A&=a+q c,\qquad B=h+c+w,\qquad
 P=a-b+q(c+w),\qquad V=b-qw .
\end{aligned}
$$
$|h|$ 无基点。确实，若有固定部分会与皮卡数一及原始性矛盾，且线性系无固定部分即无基点，见 [Huybrechts 第二章](https://www.math.uni-bonn.de/people/huybrech/K3Global.pdf#page=34)。

选一个次数 $q$ 的态射 $\mathbb P^1_c\to\mathbb P^1_a$，其图像给出 $A$。再以 $S\times\mathbb P^1_c\times\mathbb P^1_w$ 上的一般 $B$ 除子与图像相交，带上自由的 $b$ 因子，得
$$
                    i:W=A\cap B\hookrightarrow X,\qquad \pi:W\to S.
$$
所选 $B$ 丰沛无基点，一般成员光滑连通，故不可约。$W$ 是光滑不可约四维簇。其函数域为 $\mathbb C(S)(c,b)$，因为在 $S,c$ 的泛点上 $B$ 是关于 $w$ 的非零一次式，于是唯一解出 $w$。故 $\operatorname{Br}(S)\to\operatorname{Br}(\mathbb C(W))$ 单射。也可直接算
$$
                         \pi_*i^*(b w)=[S]
$$
并用[上一页第二节](./09-k3-one-support.md)的整投影公式。这次推回系数就是一。

选一般光滑 $Y\in |H|$ 与 $W$ 横截，$j:U=X\setminus Y\hookrightarrow X$。极化丰沛、本原、无基点，未要求 $2h$ 必为很丰沛。对每个固定 $q$，以下所有输入都用同一张 $W$ 和同一个 $U$。

## 二　全部输入上的整等式

任取 $f\in H^2(S,\mathbb Z)$，置 $m=(f,h)$。按[有限比较](./01-bockstein-pfaffian.md)令 $t_N(f)\in\mathrm{CH}^2(S,1)[N]$ 为 $f\bmod N$ 的权二动机提升之整连接。取相容单位根 $\epsilon_N=\{\exp(2\pi\mathrm i/N)\}$。整数 $N\ge2$ 可先取素数幂，再用系数分解。则
$$
    \boxed{\qquad
       j^* i_* \pi^* t_N(f)=m\epsilon_N\,j^*(p V)
         \quad\text{于 }\mathrm{CH}^4(U,1),
       \qquad\text{阶恰为 }N/\gcd(N,m).\qquad}                 \tag{1}
$$
没有另外引入读数核。

证明只需一条整 Chow 乘法式
$$
        2q[W]=H P+2q h V.                                      \tag{2}
$$
事实上 $K P=2q R$，其中 $R=a(c+w)+q c w$，且 $[W]=R+h A$，$A-P=V$。按[上一页第三节](./09-k3-one-support.md)得 $t_N(f)=2q t_{2q N}(f)$ 和 $h t_{2qN}(f)=m\epsilon_{2qN}p$。将 (2) 乘 $t_{2qN}(f)$，限制到 $U$ 就得 (1)。

为核对阶数，取
$$
          \lambda=(a-b)\big(cw-h(c+w)+2h^2\big).
$$
有 $H\lambda=0$，且 $\int_X\lambda p V=1$。前者将 $a+b$ 与 $a-b$ 相乘，其余因子用 $h^3=c^2=w^2=0$。后者只留 $abcw\,p$。由整弱 Lefschetz、整周期提升和权估计，如[六维例子第三节](./08-unbounded-on-sixfold.md)，遂得阶数。判别 $\operatorname{Br}$ 输入的单射与 (1) 的阶数是两回事。在 $m=0$ 时，即使 $f$ 在函数域上的 Brauer 输入不消失，推前限制后整连接仍为零。

## 三　模代数循环后的完整计算

写
$$
 L=H^2(S,\mathbb Z)/\mathrm{NS}(S),\quad
 T=H^6(U,\mathbb Z)/\operatorname{cl}\mathrm{CH}^3(U),\quad
 T_X=\operatorname{im}\big(H^6(X,\mathbb Z)\to T\big).
$$
$L$ 自由，秩二十一。则
$$
     T_X\simeq L\otimes\big(\mathbb Z^2\oplus\mathbb Z/(2q)\big),
     \qquad
     \boxed{\quad T_{\rm tors}\simeq L/(2q)L\quad}               \tag{3}
$$
且最后的同构由 $\bar f\mapsto j^*(f[W])$ 给出。

确实，开补循环可取闭包，弱 Lefschetz 与 Gysin 给出
$$
 T_X=H^6(X,\mathbb Z)\Big/
       \big(\operatorname{cl}\mathrm{CH}^3(X)+H H^4(X,\mathbb Z)\big).
$$
$T/T_X$ 嵌入 $H^5(Y,\mathbb Z)$。后者无挠，因 $H_4(Y,\mathbb Z)\simeq H_4(X,\mathbb Z)$ 无挠，故 $T_X$ 为直和因子。四次应用射影丛公式，只需保留 $L$ 与 $ab,ac,aw,bc,bw,cw$ 的乘积。这里乘 $2q h$ 只产生代数项，故所求表为 $L$ 张量
$$
            \operatorname{coker}(K:\mathbb Z^4\to\mathbb Z^6).
$$

对一张整表 $x=(x_{ab},x_{ac},x_{aw},x_{bc},x_{bw},x_{cw})$ 定义
$$
\begin{aligned}
  F(x)&=x_{ac}-x_{aw}-x_{bc}+x_{bw},\\
  G(x)&=x_{cw}-q(x_{bc}+x_{aw})+q^2x_{ab},\\
  \psi(x)&=x_{ac}-x_{bc}-q x_{ab}.
\end{aligned}
$$
在 $K r$ 上前两者为零，第三者为 $-2q r_b$。反向整恒等式为
$$
 x=K\big(x_{ab}a+x_{bc}c+(x_{aw}-x_{ac}+x_{bc})w\big)
       +F(x)bw+G(x)cw+\psi(x)R .
$$
由 $2qR=KP$ 得 (3)。$j^*(f[W])$ 只剩 $\bar f\otimes R$，且 (2) 还说明
$$
      2q\big(j^*(f[W])-m j^*(p V)\big)=0
                      \quad\text{于 }H^6(U,\mathbb Z).           \tag{4}
$$
因此 (3) 的全部挠都可由原上同调中的挠产生。取 $L$ 整基，得到二十一个独立的方向。任给 $s\ge1$ 和素数 $\ell$，同一份原始 $\bar f$ 的 $\ell^j j^*(f[W])$ 模 $\ell^{j+s}$ 为普通代数循环类的充要条件为 $j\ge v_\ell(2q)$。这时 (1) 在升阶之前已经成立。

## 四　适用范围

(1) 的乘法证明只用光滑射影曲面的有限比较。若 $S$ 换成任意整上同调无挠的连通光滑复射影曲面，$h$ 丰沛无基点，仍有 (1) 至 (4)，其中 $L$ 改为相应曲面的自由商格。$Y$ 的整弱 Lefschetz 和射影直线只贡献偶次上同调使上述计算不变。此时 $m$ 未必能取一。

所有挠方向都来自 $S$ 的二次上同调。它们在有理化时消失，故此处的严格消去未给出 $S^{21}$ 的行列式循环。
