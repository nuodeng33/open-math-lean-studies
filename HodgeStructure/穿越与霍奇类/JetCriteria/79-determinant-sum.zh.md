# 只从原簇取行列式，沿加法得到一条真支撑

给定光滑连通射影 $Y$，$\dim Y=n>0$，$a:Y\to A$，$G$ 有限且在 $A$ 上作用为恒等。有理群环幂等 $e$ 假设满足

$$
eH^j(Y)=0\ (j\ne n),\qquad V=eH^n(Y),\quad r=\dim V>0.
$$

有理直线 $\Delta=\bigwedge^r V\subset H^{nr}(Y^r)$ 由交错嵌入给出。因为 $\dim V^{i,n-i}=\dim V^{n-i,i}$，$nr$ 为偶数，直线有型 $(nr/2,nr/2)$。令

$$
s:Y^r\to A,\qquad (y_i)\longmapsto\sum_i a(y_i).
$$

**结论。** 存在唯一一条 $s$ 的纤维支撑 $\Delta$。若 $a$ 非常值，则 $\Delta$ 在 $\mathbb C(Y^r)$ 的读数为零。

证明。在 $G^r\rtimes\mathfrak S_r$ 的有理群环中取

$$
E=e^{\otimes r}\frac1{r!}\sum_{\sigma\in\mathfrak S_r}
  \operatorname{sgn}(\sigma)^{n+1}\sigma.
$$

两个因子可交换。第二因子在 Künneth 乘积上还得到 $\operatorname{sgn}(\sigma)^n$，故精确选出 $\Delta$，不保留其它次数。全群保 $s$，用[第 77 份](./77-abelian-fibre.zh.md)。

## 1. 额外能做全部酉扭曲时

设 $e=e^*$，且对每个 $L\in\widehat A$，$eH^\bullet(Y,a^*\mathcal L)$ 均仅在 $n$ 次出现，维数恒为 $r$。设

$$
F=\sum_{i=0}^n(-1)^i[eRa_*\Omega_Y^i]\in K_0(A).
$$

则该点 $c$ 满足

$$
\mathcal P_c=\bigl(\det \mathbf R\Phi_{\mathcal P} F\bigr)^{(-1)^n}. \tag{1}
$$

事实上记 $\mathcal V_i=R^{n-i}q_*(e\,(\Omega_Y^i\boxtimes \mathcal O)\otimes(a\times1)^*\mathcal P)$，其中 $q:Y\times\widehat A\to\widehat A$，$e$ 作用于推前。由恒维数及半连续性这些都是向量丛，只有所示的高阶直像存在。故 $\det\mathbf R\Phi F=(\bigotimes_i\det\mathcal V_i)^{(-1)^n}$。庞加莱线丛的加法公式把 $s$ 的扭曲拉回化为各槽拉回之积。相对 Künneth、各形式次数换位的符号和上同调换位的符号，按总次数给出第 78 份的线丛 $M=\bigwedge^r(\bigoplus_i\mathcal V_i)=\bigotimes_i\det\mathcal V_i$。这里可把 $\Omega^i$ 一律放在复形次数 $i$，各项之间微分取零，再作外积，故换位正是总次数的 Koszul 符号。这给出 (1)。

## 2. 从支撑推出代数性的范围

若 $s$ 的所有纤维余维至少 $nr/2-1$，由第 77 份第二节，$\Delta$ 已是代数类。只要 $a$ 满射等维，$s$ 等维且余维为 $\dim A$。一般这不足以直接推出代数性。取 $n$ 奇且 $e=e^*$ 时还应注意，$V$ 自带非退化交错配对，行列式本来就由配对张量的幂给出。本文着重的例子在 $n$ 偶时。
