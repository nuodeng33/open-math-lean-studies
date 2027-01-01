# 七阶弧的半正规导数等于一，其来源是同一面旗不能给出分次

沿 [XXXVII](./rank-slope-XXXVII.zh.md)。这一页不调用霍奇理论。取 $\ell\ge n+1$，令 $A$ 为 $n$ 阶矩阵。假设有一份完整旗，使
$$
                     A,\quad [g,A]
$$
同时严格降旗，即对每一级都把它送入前一级。特别 $A+x[g,A]$ 对任意 $x$ 都幂零。考虑喷射空间中曲线
$$
        c(s):\quad L=G^{-1}(A+s\tau[g,A])G,\qquad G=1+s\tau g,
                    \qquad \tau^\ell=0 .                            \tag{1}
$$
它在 $s=0$ 处的一阶项为零。以下给出所有 $\mu_i$ 的整条限制。

## 一　不必经过正则轨道就能计算

按旗的反序取基，使两个矩阵均严格下三角。取
$$
    Y_0=\operatorname{diag}(1,\tau^{-1},\ldots,\tau^{1-n}),
             \qquad Y=G^{-1}Y_0 .
$$
先用 (1) 在 $O=\mathbb C[[\tau]]$ 的完整提升。每个 $M_i=\tau^{-1}L^i$ 都保持 $Y O^n$，因严格下三角的矩阵每一步在这些槽上至少多出一个 $\tau$。且此格含 $O^n$、落在 $\tau^{1-n}O^n$。改用标准多项式提升时 $M_i$ 改变量在 $\tau^{\ell-1}\operatorname{Mat}_n(O)$，故保持稳定，且不改变 (5) 的常数项，因 $\ell-1>n-1$。

对 (5) 直接取迹。$Y_0$ 引起的项是严格下三角乘对角，迹为零。$G^{-1}$ 引起的项为
$$
 \begin{aligned}
    [\tau^0]\operatorname{tr}\left(
       -\tau^{-1}(A+s\tau[g,A])^i\,(\partial G)G^{-1}\right)
                  &=-s\operatorname{tr}(A^i g).
 \end{aligned}
$$
故 (1) 的提升 $\widetilde c$ 满足
$$
              \boxed{\quad \mu_i(\widetilde c(s))
                        =-s\operatorname{tr}(A^i g).\quad}          \tag{2}
$$
同样可对只用 $L^n=0\bmod\tau^\ell$ 的约化方案，或固定 $L(0)=A$ 的闭子方案作此计算，因为 XXXVII 前三节的格公式仅需这条幂关系。对任何代数子曲线，正规化后取到的提升唯一，故上式作为曲线上的正则函数等式成立。

## 二　直接应用到七阶

采用 XXXIV 的 $A,g$。不需再计算高次行列式，令 $B=[g,A]=vB_{\rm old}$，此处 $B_{\rm old}$ 是 XXXIV 的 $B$。一份适合的常基按序为
$$
       e_3,\ e_4,\ e_1+e_4,\ e_5,\ e_2,\ e_2+e_6,\ e_7 .
$$
直接验算，$A$ 在此基各列的像为
$$
        e_4,\ e_5,\ e_2+e_5,\ e_6,\ 0,\ e_7,\ 0 ,
$$
而 $[g,A]$ 各列的像为
$$
        0,\ -e_1-e_4,\ 0,\ 0,\ -e_2-e_6,\ 0,\ 0 .
$$

二者均严格下三角。又 $\operatorname{tr}(Ag)=-1$，$\operatorname{tr}(A^ig)=0$ 对 $i=2,\ldots,6$。所以 $\ell\ge8$ 时
$$
    (\mu_1,\ldots,\mu_6)\circ\widetilde c(s)=(s,0,0,0,0,0).
$$
这是 XXXVI 的独立复核。该结论本身仅表明这一种矩阵曲线不能用参数空间的一阶静止性消掉。它没有给出有理霍奇类的非代数例子。

## 三　什么条件使这类一阶导数必消失

写 $\mathfrak b$ 为保存给定完整旗的三角矩阵，$\mathfrak u$ 为严格三角矩阵，$A\in\mathfrak u$。用全矩阵迹配对有 $\mathfrak u^\perp=\mathfrak b$。于是
$$
  \{g:[g,A]\in\mathfrak u\}=[A,\mathfrak b]^\perp .
$$
故存在 (2) 中 $\mu_1$ 的非零导数，当且仅当 $A\notin[\mathfrak b,A]$。后一条件正是**不存在**保持该旗的 $H$ 满足 $[H,A]=A$。若存在 $H$，可按其广义特征空间分解，$A$ 把特征值 $\lambda$ 送到 $\lambda+1$。旗的各层也由这些广义特征空间直和，在每个 $\mathbb Z$ 平移族中选取整数起点即得一份使 $A$ 一次齐次的整数分次。反之任何这样的分次给出 $H$。

若 $[H,A]=A$，则 $[A^{i-1}H,A]=A^i$，故在同一旗上其余 $\mu_i$ 也都不能给非零值。

## 四　所有来自真正形式弧的缩放曲线

假设 $L(\tau)\in M_n(\mathbb C[[\tau]])$ 满足 $L^n=0$，且 $L_1=0$。取 $c(s)=L(s\tau)\bmod\tau^\ell$，$\ell\ge n+1$。则此曲线的一阶项为零。先在分式域作完整降旗，再把各子空间与标准格取交。所得子模饱和，在离散赋值环上各相邻商均自由，故能选一份适配整基 $P(\tau)$。于是 $L=P N(\tau)P^{-1}$，$N$ 在整环上严格下三角。按常值换基使 $P(0)=1$，记 $D=P'(0)$。由 $L_1=0$ 得
$$
                   [D,A]=-N_1\in\mathfrak u .
$$
第一节的格计算改用 $Y=P(s\tau)Y_0$ 即得
$$
                  \mu_i(\widetilde c(s))=s\,\operatorname{tr}(A^iD).
$$
故即使准许 $N(\tau)$ 任意高次，任一非零值都强迫在 $A$ 上有一面不相容的旗。[下一页](./rank-slope-XL.zh.md) 的有限消元将证明维数至多六时不存在这样的旗。与第二节结合，维数七恰为这类**真实弧缩放、普通一阶为零、半正规化一次不变量非零**现象的最低维数。不对所有非齐次喷射曲线提出此下界。
