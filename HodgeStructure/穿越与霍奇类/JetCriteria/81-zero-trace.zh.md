# 不检验酉扭曲也能定位。一般不变一形式的零点和

取[第 79 份](./79-determinant-sum.zh.md)的 $Y,a,e,V,r,s,E,\Delta$。这里只要求 $eH^\bullet(Y)$ 集中在 $n$ 次，不要求 $e$ 自伴。设存在不变一形式 $\omega\in H^0(A,\Omega_A^1)$，使 $\eta=a^*\omega$ 的零概形 $Z$ 有限。允许有重数。按 $a$ 在 $Z$ 上的有限个像点分解

$$
B=H^0(Z,\omega_Y|_Z)=\bigoplus_{x\in a(Z)}B_x,\qquad
m_x=\dim_\mathbb C eB_x .
$$

每个 $B_x$ 均保 $G$ 作用。则

$$
 r=\sum_x m_x,\qquad c=\sum_x m_x x\quad\text{在 }A(\mathbb C)\text{ 中}. \tag{1}
$$

右侧为第 79 份那条唯一支撑纤维的底点。不是只在除挠或数值等价后计算。

## 一　交错和给出次数

令 $K_\eta=[\mathcal O_Y\to\Omega_Y^1\to\cdots\to\omega_Y]$，微分为楔乘 $\eta$，取次数 $0,\ldots,n$。零概形有限，正则列的 Koszul 分辨给 $K_\eta\simeq\omega_Y|_Z[-n]$。对其 $e$ 部分的整体 Euler 数，先按每项的凝聚层上同调计算恰为 $(-1)^n r$，再从末项计算恰为 $(-1)^n\sum m_x$。这给第一式。重数在这里来自整个 Artin 局部环及顶形式的群作用。

## 二　底点必须出现于一形式复形的像中

用 [Popa–Schnell，第 13–15 节，尤其引理 15.1](https://people.math.harvard.edu/~mpopa/papers/one-forms.pdf#page=7) 的 Laumon 公式与 Saito 严格性。写 $W=H^0(A,\Omega_A^1)$。对 $s:Y^r\to A$，在 $Y^r\times W$ 上取由通用 $s^*\omega$ 楔乘的复形 $K_{\mathrm{univ}}$。则

$$
 \operatorname{Supp}\left(E R(s\times1)_*K_{\mathrm{univ}}\right)
 =
 \bigcup_i
 \operatorname{Ch}\big(E\mathcal H^i s_+\mathcal O_{Y^r}\big)
 \quad\subset A\times W .
$$

取全部上同调支撑之并，故不受规范平移或内部滤过次数平移影响。公式对保 $s$ 的各自同构自然，因而在 $E$ 上仍成立。由第 77 份的证明，点 $c$ 的摩天楼层在对应的反常上同调中出现，其特征簇是整条余切纤维 $\{c\}\times W$。所以专门化到给定 $\omega$ 后

$$
c\in\operatorname{Supp}(E Rs_*K_{s^*\omega}).
$$

此步只用导出基变换。通用复形各项沿 $W$ 平坦，适当推前的导出限制为专门化复形的推前。若所得在 $c$ 处零，再限制至点 $(c,\omega)$ 的剩余域仍零，与完美复形的支撑判别矛盾。

## 三　为什么不能漏点或多取某一点

$s^*\omega$ 在各因子上分开，零概形就是 $Z^r$。顶形式在 $Z^r$ 上的全局截面为 $B^{\otimes r}$，几何置换还带 $\operatorname{sgn}(\sigma)^n$。投影 $E$ 因此给出 $\bigwedge^r(eB)$。由第一式，此线等于

$$
\bigotimes_x \bigwedge^{m_x}(eB_x).
$$

把每个 $eB_x$ 取一组基，再将上式按交错嵌入展开，每个非零纯张量恰在 $x$ 处用 $m_x$ 个位置。故它向 $A$ 推前的支撑只可能是点 $\sum m_x x$。上一节迫使它包含 $c$，给出 (1)。

本式对有限零概形的每个 $\omega$ 都成立。若 $a$ 是阿贝尔簇上的二重分支覆盖，一般 $\omega$ 的零点恰落在分支除子的高斯纤维。每个简单零点上，换层在顶形式处给负号，因而也恢复[第 80 份](./80-branched-sum.zh.md)的交积公式。
