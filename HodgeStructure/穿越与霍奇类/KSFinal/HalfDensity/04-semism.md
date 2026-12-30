# 非迷向时偏差指数小，全迷向时还差哪一步

仍取 $H_n,A_n$ 的所有余维直和及 Poincaré 配对。

## 1　两向操作

若某个 $A_d^\perp$ 含 $\langle\xi,\xi\rangle\ne0$ 的有理向量，取 $u=1+[\mathrm{pt}]$，则 $\langle u,u\rangle=2$ 且 $\langle u,\xi\rangle=0$。在 $W^{\otimes d}$ 中取
$$
             N(y)=\langle u,y\rangle \xi+\langle\xi,y\rangle u .
$$
它在 $D=\langle u,\xi\rangle$ 上有两个相异非零特征值 $\pm\sqrt{2\langle\xi,\xi\rangle}$，在 $B=D^\perp$ 上为零。即使平方根为虚数，也可以在复化后计算秩。这个分裂由有理 Hodge 圆保持。

在 $r$ 个 $d$ 位块中取 $T=\sum_{j=0}^{r-1}3^jN_j$。对 $a,b\in A_n$，$\langle Ta,b\rangle=0$。事实上首项只需在[第一份](./01-threshold.md)的收缩前给 $a$ 乘上从第 $j$ 块拉回的 $u$；第二项在 $a,b$ 中交换角色。二者最终与 $\xi$ 配对的都是实际代数类，故结果为零。$u$ 和 $\xi$ 的各项次数全为偶数，移过 Künneth 块不会产生额外符号。

在特征向量的张量上，特征值为同一非零常数乘以 $\sum_j3^j\epsilon_j$，$\epsilon_j\in\{-1,0,1\}$。若至少有一个非零，最高处的绝对值大于全部低处之和，所以核恰为 $B^{\otimes r}\otimes W^{\otimes t}$。沿用[无条件维数估计](./03-density.md)，得到
$$
          2a_n-h_n\le (\dim W^d_{\rm tens}-2)^r(\dim W)^t,\qquad
          \frac{a_n}{h_n}\le \frac12+O(\theta^n),\quad 0<\theta<1 .
$$
这里 $\dim W^d_{\rm tens}=(\dim W)^d$。权重也可换成 $2^j$，最高项仍严格大于所有低项的绝对值之和。

## 2　若所有漏检空间都全迷向

否则在每一幂上，对 $x\in A_n^\perp$ 都有 $\langle x,x\rangle=0$。配对限制在有理 Hodge 类上对称，极化恒等式给 $A_n^\perp\subseteq A_n$。故 $A_n^\perp$ 正是代数类的数值根基，数值等价下的总维数恰为 $2a_n-h_n$。

这里有一个正向结果。固定 $X^n$，对 $A_n$ 另外允许用一份固定充足类的逆硬 Lefschetz 算子及其各阶版本。令 $A'_n$ 为在 $H_n$ 中用这些逆映射和正向 Lefschetz 算子、分次直和及有理线性组合生成的子空间。它包含 $A_n$ 并在原始分解下分裂。具体地，次数 $j\le\dim X^n=N$ 时，
$$
       v\mapsto v-
           L (L^{N-j+2}|_{H^{j-2}})^{-1} L^{N-j+1}v
$$
取出其本原部分，低于二次时省去第二项。逐步降低次数即可。高中次由硬 Lefschetz 换到低次。由 Hodge–Riemann 双线性关系，各本原 $(p,p)$ 实空间上的极化定号，所以 $A'_n$ 上的 Poincaré 配对非退化。另一方面
$$
                  (A'_n)^\perp\subseteq A_n^\perp\subseteq A_n\subseteq A'_n .
$$
只能有 $(A'_n)^\perp=0$，即 $A'_n=H_n$。

若固定 $X$ 已知 Lefschetz 标准猜想，因其[在乘积下保持，见 Kleiman 命题 4.3](https://download.uni-mainz.de/mathematik/Algebraische%20Geometrie/Lehre/WS23.Padische1994.Kleiman.Standard.Conjectures.pdf#page=14)，以上增补都能由代数对应完成，此时全迷向情形已经给出所有幂的有理霍奇结论。一般地，只要任意一幂的 Hodge 类即使加入这些逆操作仍不能生成，第一节的指数衰减便适用。至于仅用代数类的复合、乘法和置换继续改进第二节的情形，[下一份](./05-sharp.md)给出具体界限。
