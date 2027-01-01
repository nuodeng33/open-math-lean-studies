# 任意亏格的紧底和任意有限单值，Abel 行列式支撑在一枚指定的点

令 $\pi:C\to B$ 是光滑连通复射影曲线的 Galois 盖，群 $G$ 可任意，$b=g(B)\ge1$。沿 [304](./sum-jacobian-twist.md) 记最大平展阿贝尔商 $\Gamma$。$A=J_B$，仍用 $[x-o]$ 作 Abel 位置。给任意复表示 $V$ 写
$$
 \begin{gathered}
      h_V=\dim V-\sum_{\ell\in\widehat\Gamma}
                   \dim\operatorname{Hom}_G(\ell,V),\qquad
      m_{V,x}=\dim V-\dim V^{I_x},\\
      r_V=(2b-2)h_V+\sum_x m_{V,x},\qquad
       \kappa_V=\left\langle h_VK_B+\sum_x m_{V,x}x\right\rangle .
 \end{gathered}
\tag{1}
$$
$I_x$ 为任一处惯性群。令 $M_V=\operatorname{Hom}_G(V,M)$，这里 $M$ 是 [301](./sum-jacobian-high.md) 的相对迹零对象。

**工作定理。** 绝对 Betti 仅留 $r_V$ 维一次，且
$$
      \operatorname{Sym}^{k}_\star M_V=0\quad(k>r_V),\qquad
        D(M_V)=\operatorname{Sym}^{r_V}_\star M_V
                  \text{ 在相对 Chow 内支撑于 }\kappa_V .
\tag{2}
$$
对不通过 $\Gamma$ 的每个不可约 $V$，这给原来 $C$ 的该块上任一原始矩阵幂等的行消失。对任意换底上的 Chow 群仍能按 [298](./sum-finite-brauer.md) 第三节使用。$h_V$ 不一定是原秩，尤其通过 $\Gamma$ 的不可约块已全扣除。$b>1$ 时**无分歧不可约**而秩大于一的部分仍留在 (2) 中。

## 一　诱导情形的分流

沿曲线推前的未移位单槽 $M_V$，一般秩 $h_V$，在 $x$ 处秩为 $h_V-m_{V,x}$。确实未去掉平展部分前一般茎是正则表示，分歧处是按 $I_x$ 取不变的对应位置。所有 $\Gamma$ 字符在一般茎各出现一次，在每处茎均不损失，恰被 [301](./sum-jacobian-high.md) 的 $R$ 去掉。按 (1) 的 Euler 积分即得一次维数，301 已得高阶消失。

取 $V=\operatorname{Ind}_H^G\chi$，$D=C/H$，$\phi:D\to B$，$\Sigma$ 是 $\chi$ 对 $C\to D$ 的有效分歧集。按 [298](./sum-finite-brauer.md) 式 (2)，
$$
            m_{V,x}=\sum_{a\in\phi^{-1}x}
                    (e_a(\phi)-1+\mathbf1_\Sigma(a)).
$$
若 $\chi$ 在 $H$ 上等于某一 $\ell\in\widehat\Gamma$ 的限制，$\Sigma$ 为空，$V$ 中通过 $\Gamma$ 的角色有 $[\Gamma:\bar H]=\deg(D_0/B)$ 枚，各一次。此时 $r_V,\kappa_V$ 即对 $D\to B$ 取 [303](./sum-jacobian-point.md) 的参数，由 304 已得 (2)。

否则 $V$ 中没有通过 $\Gamma$ 的角色，由 Frobenius 互反即可知。此时
$$
       M_V=\operatorname{Hom}_H(\chi,h(C/A)),\qquad
       r_V=2g(D)-2+|\Sigma|,\qquad
       \kappa_V=\left\langle\phi_*(K_D+\sum_{a\in\Sigma}a)\right\rangle,
$$
其中 $h(C/A)$ 指整个带标记曲线。若 $r_V=0$，由 301 的相对消失得 $M_V=0$，且 (1) 给 $\kappa_V=0$。否则令 $k=r_V$。

## 二　不从底来的字符

若 $\Sigma$ 非空，直接按 [297](./sum-finite-induced.md) 第二节，只需将最终的和改为 $J_B$ 上标记的和，逐行求值独立的唯一例外 $K_D+\sum a$ 仍因 $\kappa_V$ 已删而避开。得 (2)。

若 $\Sigma$ 为空，则 $g(D)\ge2$，$\chi$ 非平凡。沿 297 式 (3)，
$$
 Y'= C^k/\big(\ker(\chi^{\boxtimes k})\rtimes\mathfrak S_k\big)
        \simeq \operatorname{Sym}^k D\times_{\operatorname{Pic}^k D}J'
$$
用一份有限平展循环同源 $J'\to\operatorname{Pic}^kD$。取 $Y'$ 上这循环群的指定忠实字符幂等 $p_\chi$，按 297 同一有限平坦推拉，所得对象就是 $D(M_V)$。这时可直接造出一枚点 Tate 箭头。$|K_D|$ 在 $Y'$ 上方是互不相交的若干份拷贝，按该循环群正则搬运，每一份在 Abel 和底都映到 $\kappa_V$。每份自交为 $(-1)^{g(D)-1}$，由 [302](./sum-jacobian-pfaffian.md) 第一节及平展局部同构即知。

取其中一份 $Z$，用 $p_\chi Z$ 作从点 Tate 到 $D(M_V)$ 的箭头，反向用 $Z^{\mathrm t}p_\chi$。在点上复合是自交除以循环群阶，非零。由于 $D(M_V)$ 在相对卷积下可逆，按 303 第二节得同构。这里用 $Z^{\mathrm t}p_\chi$，没有把非实字符幂等误作自转置。

## 三　全体

最后按 298 第二节的 Brauer **整数**诱导式。$h_V,m_{V,x}$ 对直和可加，故 $r_V$ 和 $\kappa_V$ 同样可加。在 296 的范畴上取最高对称幂并用逆对象消去另一侧的项，支撑相加得到 (2)。

本页不主张任意非实角色的最高行均为 Tate。点支撑与该点上的实际动机类型需要分开。
