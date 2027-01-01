# 稀薄余维独审（二）首个缺失次数本身处于临界时的精确比值

沿 [一](./thin-I.zh.md)。仍设 $s<i\le d$，$j<i$ 的纯逆均已代数，$p\to\infty,\ p=o(n)$。定义
\[
 F_0(t)=\sum_{j<i} b_jt^j,\qquad F_1(t)=F(t)-F_0(t),\qquad
       \frac{t F'(t)}{F(t)}=\frac{2p}{n}.
\]
本页处理
\[
      nt^{i-1}\longrightarrow\infty,\qquad
      nt^i\longrightarrow\gamma\in[0,\infty).
\]
没有要求 $nt^d$ 正下界。若第 $i$ 次是首个逆缺失处，则 $i<d$，本页系数正好在主册 1516 两种尺度**之前**。

对 $J=G_0$ 或 $H_0$，记 $\Gamma(J)$ 为 $J\times S^1$ 在 $L_\mathbf C$ 上按 $z^jg|_{V_j}$ 的像，$e_j(J)$ 为加进第 $j$ 次时该像的维数增量。置
\[
 v_n(J)=\prod_{s\le j<i}\left(\frac{nt^j}{F_0(t)}\right)^{-e_j(J)/2}.
\]
以 $C(J)>0$ 记主册 1519 对此截断表示的首项常数。

**手证公式。** 对主册 1516 的代数交数秩 $b_{n,p}$ 与霍奇维数 $h_{n,p}$，有
\[
\begin{aligned}
 \frac{t^{2p} b_{n,p}}{F(t)^n}
  &\sim v_n(G_0) C(G_0) e^{-\gamma b_i}
            \sum_{r=0}^{\infty}\frac{\gamma^r}{r!}p_r,\\
 \frac{t^{2p} h_{n,p}}{F(t)^n}
  &\sim v_n(H_0) C(H_0) e^{-\gamma b_i}
            \sum_{r=0}^{\infty}\frac{\gamma^r}{r!}c_r .
\end{aligned}                                                        \tag{1}
\]
两边的级数均自一开始，且各自被 $\exp(\gamma b_i)$ 控制。公式给出两个**各自**的首项，即使低次群维数不同亦可用。

## 一、固定高位个数

取 $J=G_0$ 时写 $B_{r,a}=P_{r,a,\mathbf C}$，取 $J=H_0$ 时写 $B_{r,a}=M_{r,a,\mathbf C}^N$。记
\[
   f(g,z)=\frac{\sum_{j<i} t^j z^j\operatorname{tr}(g|V_j)}{F_0(t)}.
\]
由上页的纯总次数及交数秩公式，(1) 任一左侧精确为
\[
 \sum_{r=0}^n\binom nr\frac{F_0(t)^{n-r}}{F(t)^n}
       \sum_{a\ge ir} t^a
           \int_{J\times S^1} z^{a-2p}
                  f(g,z)^{n-r}\operatorname{tr}(g|B_{r,a})\,dg\,dz . \tag{2}
\]

$r$ 个高槽先选位置，其它低槽按实际总次列举。即使若干位置出现相同的表示，投影表仍为各自独立的直和，所以没有另除置换群。$r,a$ 固定时积分为
\[
                 v_n(J)\bigl(C(J)\dim B_{r,a}+o(1)\bigr).          \tag{3}
\]
核对主册 1519 中用到的三点。

1. 低次上 $s=1$ 时，$V_1$ 的不变非退化配对已经保证核中 $z=\pm1$，无需低次含 $V_2$。$s=2$ 时有 $i>2$，固定向量 $h$ 仍在。若 $z=-1$，则 $g$ 是低次奇偶算子，在 $B_{r,a}$ 上为 $(-1)^a$。对 $P_{r,a}$ 用其低次来源的总重量奇偶，对 $M_{r,a}^N$ 用全群中的奇偶提升即可。所以额外因子 $z^a\operatorname{tr}(g|B_{r,a})$ 在核上就是 $\dim B_{r,a}$。
2. 此处仍用全 $F$ 决定的 $t$，故
\[
       (n-r)t F_0'(t)/F_0(t)-2p=O(nt^i+r t^s)=O(1).
\]
在主部角度 $\theta=O((nt^s)^{-1/2})$ 下，残余一次相位趋零。$n-r$ 代替 $n$ 亦不改二次项及体积首项。低次所有尺度发散，未留临界核积分。
3. 额外迹在全群绝对值至多 $\dim B_{r,a}$。沿用 1519 第二节的单位球覆盖和壳层估计，故可先在有界坐标用前两项，再去掉有界限制，得到 (3)。

当 $r$ 固定，$a>ir$ 的全部项相对 $v_n(J)$ 为 $O_r(nt^i)^r O_r(t)$，故趋零。$a=ir$ 时
\[
 \binom nr t^{ir}\longrightarrow\frac{\gamma^r}{r!},\qquad
 \frac{F_0(t)^{n-r}}{F(t)^n}
          \longrightarrow e^{-\gamma b_i},
\]
由此得到 (1) 中逐项的首项。

## 二、余项只用绝对值上界

对两群分别估计，无需对分子放入预设的正下界。由主册 1519 (2)，
\[
               \int_{J\times S^1}|f|^{n/2}\ll_J v_n(J).
\]
故对所有 $r\le n/2$，(2) 中固定 $r$ 的总贡献的绝对值不超过
\[
 \begin{aligned}
  C'v_n(J)\binom nr\frac{F_0(t)^{n-r}}{F(t)^n}
                \sum_{a\ge ir}t^a\dim B_{r,a}
   &\le C'v_n(J)\binom nr\frac{F_0(t)^{n-r} F_1(t)^r}{F(t)^n}\\
   &\le C'v_n(J)\frac{A^r}{r!}.
 \end{aligned}
\]
这里 $A$ 是 $n F_1(t)/F_0(t)$ 的固定上界，存在性只用 $nt^i=O(1)$。剩下的 $r>n/2$ 直接用 $|f|\le1$，总和至多 $\sum_{r>n/2}A^r/r!$，小于 $n$ 任一负幂，而 $v_n(J)\ge n^{-\dim\Gamma(J)/2}$。故可按上述两个范围分别取极限，(1) 得证。

## 三、何时严格失去比例

若 $\dim G_0>\dim H_0$，逐次微分共同核的维数增量满足 $e_j(G_0)\ge e_j(H_0)$，至少一处严格。因为每个增量是前次共同核对第 $j$ 份表示的微分像维数，这些像逐个包含；全体核在 $J\times S^1$ 上只有共同的两元号。所有有关尺度发散，故比例趋零。

若维数相等，$H_0=G_0^\circ$。两个群的局部积分相同，概率 Haar 密度之比为 $[G_0:H_0]^{-1}$，因为新增的各连通分支对 $\Gamma$ 的像没有被两元核吞掉。故
\[
          \lim\frac{b_{n,p}}{h_{n,p}}=
           \frac1{[G_0:H_0]}
           \frac{\sum_{r\ge0}\gamma^r p_r/r!}
                {\sum_{r\ge0}\gamma^r c_r/r!}.                       \tag{4}
\]

在 $\gamma>0$ 时，若 $i$ 是首个纯逆缺失次数，那么极限必小于一。低次两群不同时已经由维数或指数得到。只在 $G_0=H_0$ 时用上一页 (3)，并有定量界
\[
                  \lim\frac{b_{n,p}}{h_{n,p}}
                  \ \le\ 1-\tfrac12\gamma^2 e^{-\gamma b_i}.
\]
若 $\gamma=0$ 且两群相同，极限就是一，即使并未给第 $i$ 次以后的代数性。主册 1520 中 $nt^i\to\infty$ 的缺失情形则另由保次算子得到趋零。

本页在假设首个缺失次数存在时说明怎样测量其出现。没有证明这种缺失存在，亦没有把有限临界值的极限一误读为全部幂上所有更高次数已知。
