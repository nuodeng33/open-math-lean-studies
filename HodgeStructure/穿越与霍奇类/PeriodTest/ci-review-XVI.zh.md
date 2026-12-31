# 非约化完全交的独立复核 XVI　从真实余维统一控制各阶周期矩阵

这一页取消 XV 中先挑 $Q$ 再测试二阶的次序。**先控制高阶泛函本身的秩，再挑对它有用的几何。** 只用 XIV 的乘积界、真实解析分支的微分和普通极点阶关系。用于 XVII 的新工作手证。

$N=2m,\ m=n+1,\ n\ge2,\ d\ge3,\ s=m(d-2),\ q=s-d$。记 $D_j=\dim S_j=\binom{N-1+j}{N-1}$。取原始有理 $(n,n)$ 类 $\lambda$ 的 Hodge 轨迹内一份光滑解析片，其实际余维为 $\gamma$。可在固定约化不可约分支的光滑开部工作。这里不要求周期方程给出的概形光滑或约化。$M_r$ 为 III 的真实周期，作用在 $S_{s+rd}$。写
$$
 E_r=\operatorname{im}\left(
       S_{(r+1)d}\longrightarrow S_q^\vee,\quad
       A\longmapsto[P\mapsto M_r(P A)]\right).
$$

**结论。** 对一切 $R\ge0$，
$$
 \begin{aligned}
      h_{M_R}(q)=\dim E_R
          &\le \gamma\sum_{j=1}^{R+1}j\,\frac{D_{jd}}{D_d},\\
      h_{M_R}(a)
          &\le \gamma\frac{D_{s+Rd-a}}{D_q}
                    \sum_{j=1}^{R+1}j\,\frac{D_{jd}}{D_d}
            \qquad (0\le a\le (R+1)d).
 \end{aligned}
 \tag{1}
$$
$h_{M_R}(a)$ 表示 $\dim(S/\operatorname{Ann}M_R)_a$。第一行对 $R=0$ 就是通常切空间界。阶数固定时，两行右端在 $d$ 充分大时只比真实余维多常数倍，即使分支有任意曲率也如此。

## 一　低阶误差全部进同一个空间

由定义消掉分子的一枚 $F$，
$$
                    M_r(F B)=(m+r-1)M_{r-1}(B),
                         \qquad r\ge1.
$$
故 $E_0\subseteq E_1\subseteq\cdots$，且 $\operatorname{Ann}M_r\subseteq\operatorname{Ann}M_{r-1}$。令 $E_{-1}=0$。对每个 $P\in S_q$，考虑解析函数
$$
         f_P(F')=\int_{\lambda(F')}\operatorname{Res}
                              \frac{P\Omega}{(F')^{m-1}} .
$$
它在该片上恒为零。令 $T\subset S_d$ 为实际切空间，任取 $r+1$ 份 $G_i\in T$，在同一参数图中求混合导数。全部一阶项给
$$
        (-1)^{r+1}(m-1)\ M_r(PG_1\cdots G_{r+1}).
$$
其余项按链式法则是若干 $M_{j-1}(P H_1\cdots H_j)$ 的常数倍，$1\le j\le r$，每个 $H_l\in S_d$ 是参数图在若干方向上的导数，选图与方向后**不依赖于 $P$**。因此这些余项作为 $P$ 的泛函全在 $E_{r-1}$。可得
$$
            M_r\bigl((\,\cdot\,)T^{r+1}\bigr)\subseteq E_{r-1}.
$$
没有假设曲率小、曲率为零或曲率还落在切空间。

## 二　真正新增的维数

由上一式，新增维数满足
$$
       \dim E_r-\dim E_{r-1}
             \le \operatorname{codim}_{S_{(r+1)d}}T^{r+1}
             \le (r+1)\frac{D_{(r+1)d}}{D_d}\gamma.
$$
末项由 XIV 的 (1) 直接迭代。求和后再用 XIV 的 (2) 即得本页 (1)。所有值都在同一个 $S_q^\vee$ 中比较，没有把不同次数的矩阵作未经识别的相加。

还可把 $\sum j D_{jd}/D_d$ 用各 $\operatorname{codim}T^j$ 的实际值替换。数学上最有用的是固定到第四阶导数即 $R=3$，其结论见下一页。
