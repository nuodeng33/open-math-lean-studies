# 512　任意曲线的细管实现，与固定阶数 d₀(r−1)

完成 [510](./510-curve-thin.zh.md) 的充分性。取 [511](./511-curve-abel.zh.md) 的 $d_0,\mathscr L$，把它给出的标记环路用于 510 第二节，按固定非零次数重复或反向。用 [487](./487-quartic-holomorphic.zh.md)–[488](./488-quartic-ideal.zh.md) 得到含 $M$ 的仿射开部 $U$、实际图 $W\subset U\times B$ 及其投影 $D_{\rm alg}$。此时
$$
                  [W]\big|_{M\times B}=c\,w\boxtimes\eta,\qquad
                         c\in\mathbf Q^\times .
$$
在第 $r$ 次陈类中来自曲线的低次项相乘为零。取图的整倍数和实际丛、曲线扭转时各门槛都在选定管宽前固定。$D_{\rm alg}$ 的理想由 $q$ 枚全局函数生成，沿 $M$ 横截，实法标架为它们的复坐标。

## 一　固定线性系内仍可精确包含复图

取 $T$ 足够小，避开预先固定的 $o\in B$。$D'=D_{\rm alg}\cap M$ 上的标记先由原圈参数拉回，再发生任意小的扰动。按 511 第二节，连同另一批点一起校正后，得到标记始终简单的连续除子表，仍能在支撑限于 $T$ 的完整线性系内收缩。因此沿 $D'$ 的管向外作收缩，再于管外取常值，得全 $M$ 的除子表。

按 $o$ 处求值归一，使用固定仿射空间
$$
                 \{v\in H^0(B,\mathscr L): v(o)=1\}.
$$
$H^0(\mathscr L(-o))$ 在 $B-\{o\}$ 的每个位置仍能任意取值，因为 $d_0\ge2g+1$，减去 $o$ 及另一枚点后一次上同调为零。故 [497 第三节](./497-ellipse-graph.zh.md) 的核丛系数逼近沿整个 $D_{\rm alg}$ 成立。先在 $D'$ 逼近，再由法坐标生成的理想在 $M$ 上校正，不动复图。充分逼近后，删去图上非简单处投影及会伤及给定标架的复坏集，得固定线性系中一份相对除子
$$
                     W\subset\Sigma\subset U\times B
$$
有限平坦 $d_0$ 次，沿图平展。这里仍可缩小 $U$ 但不删 $M$。

## 二　有限平坦直像的整平凡化

记 $p:\Sigma\to U$。与椭圆情形有一处差别，$p_*\mathcal O_\Sigma$ 现在先取得稳定平凡性。由相对除子正合列，
$$
 0\to\mathcal O_U\to p_*\mathcal O_\Sigma
     \to H^1(B,\mathscr L^{-1})\otimes\mathcal O_U
                     \to H^1(B,\mathcal O_B)\otimes\mathcal O_U\to0.
$$
各向量丛在仿射上按短列分裂，所以 $[p_*\mathcal O_\Sigma]=d_0$ 在整 $K_0(U)$ 中成立。无需先给它实际代数标架。

按 [498](./498-ellipse-module.zh.md)，在 $\Sigma$ 上从 $\mathcal O_W$ 的有限投射消解取其秩零虚类。沿 $p^{-1}(M)$，带支撑类仍是 $S^{2q}$ 的 Bott 元拉回，因标记点简单且法向由 $q$ 枚函数给出复标架。故可先稳定再去列，取一枚真正的谱丛 $F$ 使
$$
          [F]=q[\mathcal O_\Sigma]+[\mathcal O_W],
                         \qquad\operatorname{rk}F=q .
$$
该步骤所有截面都先在底取有限直像后进行逼近，不要求在非实的各谱根上用共轭坐标。将它推到底后，由 $p_*\mathcal O_W=\mathcal O_{D_{\rm alg}}$ 的 Koszul 公式给 $[p_*F]=q d_0$。因 $q d_0\ge N$，拓扑稳定平凡推出在 $M$ 上真实平凡，再作实正则逼近取标架。

由 $\mathcal O_\Sigma$ 的两项消解，其陈特征只来自 $B$，而 $\operatorname{ch}_r(\mathcal O_W)=[W]$。因此 $F$ 视为 $U\times B$ 的相干层即为所求，纤维长度 $d=q d_0$，读数倍率 $c$ 与管宽无关。这也解释了为何圈上的绕行可任意细，却不必让总阶数随精度增长。
