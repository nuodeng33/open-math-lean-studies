# 用有限次合成代替谱投影，并把次数写成精度的函数

本页是二倍尺度法第四节的独立替换。只用有理代数运算，估计中允许乘实标量。不需要实际计算特征值、最小多项式或复围道。仍用该稿的记号，额外假设 $e=2f-1>0$，其中 $f$ 是归一化并对称化后与 $x^{\otimes r}$ 的平方重合。

## 一　尾块的迹范数直接受控

在 $s$ 个位置的整个上同调上，记
$$
 A=A_0+F,\qquad A_0=\alpha P+B,\qquad P=hh^\top,\quad
 b=1-p_s,\quad \eta=2\sqrt{p_s-p_{2s}} .
$$
延长 $B$ 使其在 $h$ 上为零。由前稿，$\alpha\ge b+e$，$F$ 秩至多二、算子范数至多 $\eta$。还有
$$
                      \|B\|_1\le b,\qquad \|F\|_1\le2\eta .
$$
第一式因 $B$ 由剩余张量 $u$ 与自身沿另一块配对，再按本块交型作算子。两端矩阵的 Hilbert–Schmidt 范数均为 $\|u\|=\sqrt b$，中间和端点的交型与奇偶号都是正交矩阵。直接把矩阵积沿中间指标写为秩一项之和，用迹范数三角不等式与 Cauchy–Schwarz 即得。

任意正整数 $n$ 都有
$$
 \left\|\frac{A^n}{\alpha^n}-P\right\|_1
     \le \left(\frac b\alpha\right)^n
          +2n\,\frac{\eta}{\alpha}\left(1+\frac{\eta}{\alpha}\right)^{n-1}.     \tag{1}
$$
确实 $P B=B P=0$，尾项的迹范数至多 $b^n$。对 $A^n-A_0^n$ 逐因子换一次，取中间差项的迹范数和其余因子的算子范数。偏超迹后目标端的算子范数仍受 (1) 控制。

## 二　明确的操作次数

给任意正整数 $L$，令
$$
                  n=\left\lceil L\alpha/e\right\rceil .
$$
此处 $\alpha$ 只是帮助选取 $n$，可以把 $1$ 到 $\lceil L/e\rceil$ 内所有整数都尝试，因为 $\alpha\le\|t\|^2=1$。由 $\alpha\ge e$ 得
$$
       L\le ne/\alpha\le L+1,\qquad
       n\eta/\alpha\le (L+1)\eta/e .
$$
当 $(L+1)\eta/e\le 1/2$ 时，(1) 至多为
$$
                      \frac1{1+L}+4(L+1)\eta/e .                        \tag{2}
$$
第一项用 Bernoulli 不等式，$(1-e/\alpha)^n\le1/(1+ne/\alpha)$。第二项可用 $(1+\eta/\alpha)^n\le1/(1-n\eta/\alpha)$，由 $(1-u)^n\ge1-nu$ 及 $(1+u)(1-u)\le1$ 得出。

特别地，若
$$
                      e^2\lfloor\log_2 r\rfloor \ge64(L+1)^4,
$$
则 $\eta/e\le1/(4(L+1)^2)$，故偏超迹后的算子误差至多 $2/(1+L)$。这个操作仅需要 $n$ 次合成，每份 $A$ 由两份对称化的原张量取得。每个候选对应有理，只是为了同一尺度估计时乘了实数。所有 $(s,n)$ 的有理张成不需要识别 $\alpha$ 或任何未知谱数据。

在 $e\sqrt{\lfloor\log_2r\rfloor}\to\infty$ 的子列上，对任意 $L$ 都有可用项。取闭极限和有理下降，得到同一份精确有理代数投影。若取第 1115 份的非正交参照 $b_0$，每个 $(s,n)$ 的实际候选还可直接作用于 $b_0$，这些有理类的张成包含所求的图。按有理坐标枚举和求解线性方程即可在有限步认出达到，无需知道最初何时达到。
