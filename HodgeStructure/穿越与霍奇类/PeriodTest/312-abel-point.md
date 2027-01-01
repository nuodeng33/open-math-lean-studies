# 312　紧曲线上的外幂卷积，最高次只剩一枚指定的线丛

工作手证。设 $B$ 为任意光滑连通复射影曲线，亏格 $g\ge1$。给一份有理代数可构造复形 $A$，一般处为秩 $h>0$ 的局部系统移一位，茎欧拉函数为
$$
          \chi(A_x)=-h+\sum_{a\in \Sigma}m_a 1_a(x),\qquad m_a\ge0 .
$$
假设在 $B$ 上扭任何复秩一局部系统后，全局上同调都只在零次。令
$$
   e=2g-2,\qquad M=\sum_a m_a,\qquad r=he+M,\qquad
                       r-e\ge2 .
$$
沿
$$
       \alpha_r:B^r\to{\rm Pic}^r(B),\qquad
                 (x_i)\mapsto\mathcal O_B\left(\sum_i x_i\right)
$$
取适当直像及交替项，使用导出交换号。则有
$$
   \boxed{\quad (R\alpha_{r*}A^{\boxtimes r})^{\rm sgn}
                \simeq\mathbb Q_{\{\kappa\}},\quad
   \kappa=K_B^{\otimes h}\otimes\mathcal O_B\left(\sum_a m_a a\right).
                         \quad}                                     \tag{1}
$$
不仅确定支撑，而且右边是无移位的一维点层。不需要 $B$ 的两个端点，也不需要预先知道任何乘积的霍奇类代数性。在 $g=1$ 时 $e=0$，$K_B$ 平凡。若 $g>1$ 且 $h\ge2$，不等式 $r-e\ge2$ 自动满足。

## 一　反常性来自全部秩一扭曲

将每份 $\operatorname{Pic}^n(B)$ 用一枚基点的 $n$ 倍识别为 Jacobian。在 Jacobian 上任意秩一局部系统沿和映射拉回，即为同一份 $B$ 上局部系统逐个外乘。此识别与置换相容，可先在所有位置都为基点时取标架，故没有额外的符号。由投影公式与 Künneth，对任意 $n$，
$$
     K_n=(R\alpha_{n*}A^{\boxtimes n})^{\rm sgn}
$$
在全部秩一扭曲下只在零次有上同调，就是单份零次的普通外幂。单份维数是茎欧拉函数沿 $B$ 积分所得的 $r$。

按 [Schnell，Holonomic D-modules on abelian varieties，定理 7.4](https://www.math.stonybrook.edu/~cschnell/pdf/papers/holonomic.pdf#page=9)，阿贝尔簇上复可构造复形为反常层，当且仅当其第 $i$ 次上同调的秩一扭曲非零轨迹的余维至少为 $2|i|$。这里 $i\ne0$ 时轨迹为空，故每份 $K_n$ 均为反常层。复化可检测有理反常性。特别 $n=r$ 时，只需证明茎欧拉函数是一枚点的示性函数。确实，若反常层在该点外有支撑，在其中一个极大不可约支撑稠密光滑开部上必为非零局部系统移位，欧拉数不可能处处为零。

例如 $A$ 为一份曲线上局部系统 $V$ 移一位的中间延拓，在开部没有来自整条底曲线的秩一局部系统作子或商时，集中性满足。因为负一次全局群是开部平坦截面，正一次对偶同理；上述条件同样排除所有秩一扭曲的这些群。此时 $m_a=\operatorname{rank}(T_a-1)$ 是相应局部单值的变动秩。

## 二　茎欧拉函数的母函数

在各 $\operatorname{Pic}^n(B)$ 上的可构造函数按线丛张量积和欧拉推前作卷积，保留次数。写 $[a]$ 为 $\mathcal O_B(a)$ 处的点函数，
$$
        P_n=(\operatorname{Sym}^n B\to\operatorname{Pic}^n B)_* 1,
                  \qquad P_0=[\mathcal O_B].
$$
则
$$
  \sum_{n\ge0}\chi((K_n)_{-})u^n
       =\left(\sum_{n\ge0}(-u)^n P_n\right)^h
                             \prod_a(1+u[a])^{m_a}.                 \tag{2}
$$
为核对负号，按主册 1525 的有限置换迹，将长度 $b$ 的一个循环的固定胞腔贡献沿 $x\mapsto\mathcal O_B(bx)$ 推前。它使用的是单份茎的欧拉数乘 $(-1)^{b-1}$。按循环数求和得到指数母函数中的
$$
     \sum_{b\ge1}\frac{(-1)^{b-1}u^b}{b}
                   (x\mapsto\mathcal O_B(bx))_*\chi(A_x).
$$
指数化对和变成乘积。点部分直接给 (2) 的末乘积。常数 $-1$ 部分把每个循环换为 $(-1)^b$，所以取到次数 $n$ 即为完整的无号置换平均乘 $(-1)^n$。无号平均的纤维欧拉数就是到对称幂取商后的 $P_n$，由有限群取有理不变量正合可知。重复 $h$ 份即得 (2)。

## 三　正好在最高次消掉所有常数

$P_n(L)=h^0(B,L)$，因为 Abel 纤维为完整线性系。由 Riemann–Roch，
$$
              P_e=(g-1)\mathbf 1+[K_B],\qquad
              P_{e+b}=(g-1+b)\mathbf 1\quad(b>0).
$$
记 $\mathbf 1$ 为所在 Picard 分量上的常数一。与任意项卷积时，它只取该项全体欧拉积分再乘常数一。两常数卷积为零，因为正维 Jacobian 的欧拉数为零。

把 $\sum(-u)^nP_n$ 拆成到 $e$ 次为止的截断（第 $e$ 次只留 $[K_B]$）和从第 $e$ 次起的常数尾。截断各次全体欧拉积分的母函数恰为 $(1+u)^e$。例如对上节中单个常数 $-1$ 的指数母函数取欧拉积分，读出 $\exp(\sum_{b\ge1}e(-1)^{b-1}u^b/b)$；被删的常数尾不改变积分。

在 (2) 的第 $r$ 次，完全不用常数尾时只能每项取最高次，得唯一的点 $[\kappa]$。恰用一次常数尾时给
$$
       h\mathbf 1\sum_{b=0}^{r-e}
                     (-1)^b(g-1+b)\binom{r-e}{b}=0 ,
$$
因为 $r-e\ge2$。更高的常数尾出现份数已由卷积消掉。这就证明 (1)。
