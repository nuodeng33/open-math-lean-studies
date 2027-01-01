# 二次三维截面上的零代价 I　任意代数方向都有显式的整丛

**工作手证。** 与主线第 1311 份相同，固定 $Q=Q^4$、$D=Q^3$ 光滑线性截面、超平面反射、$\eta$ 为两族平面类之差。$X$ 为任意光滑连通复射影簇，$s=\dim X\ge p\ge1$。令 $A^p(X)$ 表示有理代数循环的有理上同调像。沿用该页的 $j$ 读数，即第 $p+2$ 片普通微分陈特征限系数到 $X\times D$，取 $H^p(X,\Omega_X^p)$ 和 $Q$ 的反号 $\eta|_D$ 分量。

**结论。** 给定任意 $y\in A^p(X)$，存在实际丛 $\mathcal F$，定义在整个 $X\times Q$ 上，满足
$$
 \begin{aligned}
        \operatorname{rk}\mathcal F&=16s,\\
        [\mathcal F|_{X\times D}]&=16s[\mathcal O]\quad
                                      \text{在整 }K_0(X\times D),\\
        j(\mathcal F)&=q y,\qquad q\in\mathbb Q^\times .
 \end{aligned}                                                         \tag{1}
$$
在每个 $\{x\}\times D$ 上都是算术 Cohen–Macaulay 丛，且对每一条光滑平面二次曲线 $C\subset D$ 有
$$
          \mathcal F|_{\{x\}\times C}\simeq
             \mathcal O_{\mathbf P^1}(-1)^{8s}
                     \ \oplus\ \mathcal O_{\mathbf P^1}(1)^{8s}.
                                                                         \tag{2}
$$
特别第 1313 份的 $L$ 在全部纤维、全部这种曲线上同时为零。若只取二层，任一 $y\in A^p(X)\otimes_\mathbb Q\mathbb C$ 都能精确取得，秩至多 $16s\dim A^p(X)$，同样有约化整等式和全部分裂次数为 $\pm1$。

## 一　先在 $X$ 上同时制造相反整类

取一份整秩零虚类 $\beta$，其普通陈特征在 $1,\ldots,p-1$ 次为零、第 $p$ 次为 $qy$。可由有理代数循环相应的结构层取整线性组合后清分母得到，只需其首非零陈特征，亦可用 Adams 插值。写 $\beta=[P]-[Q_0]$，两丛同秩 $u\ge s$。取很丰沛 $H$ 及充分大 $a$，使 $P(a),Q_0(a)$ 全局生成。在两边分别施行
$$
 0\to\mathcal O^{u-s}\to P(a)\to M_P\to0,\qquad
 0\to K_P\to\mathcal O^{u+s}\to P(a)\to0
$$
以及 $Q_0$ 上的同式。一般选择的失败条件各余维 $s+1$，故可以处处达秩。置
$$
              A=M_P\oplus K_{Q_0},\qquad B=M_{Q_0}\oplus K_P,\qquad R=2s .
$$
于是
$$
       [A]=R+[\mathcal O_X(a)]\beta,\qquad
       [B]=R-[\mathcal O_X(a)]\beta,\qquad [A]+[B]=2R                   \tag{3}
$$
在整 $K_0(X)$ 成立，且 $\mathrm{ch}_p(A-B)=2qy$。同扭不改变这一次，因为更低次数都零。这里没有假设任意正秩虚类都能按原秩实现。

## 二　两份自旋丛与补偿

用 Plücker 模型 $Q=\operatorname{Gr}(2,4)$。记 $U$ 为 tautological 子丛，$W$ 为秩二商丛，置
$$
                   S_+=U,\qquad S_-=W^\vee .
$$
$S_\pm^\vee=S_\pm(1)$，由 tautological 列及对偶有
$$
                 [S_+]+[S_-(1)]=[S_-]+[S_+(1)]=4 .
$$
光滑超平面 $D$ 对应一份非退化交错型，$D$ 是二维 Lagrangian 子空间的参数空间，故 $U|_D=W^\vee|_D=:S$。一般固定向量给 $W$ 的一份截面，零轨迹为含该向量的平面族；一般固定协向量给 $U^\vee$ 的截面，零轨迹为包含于其核的平面族。两者在 $Q$ 中恰是两张不同族的极大平面。因此
$$
                    \mathrm{ch}_2(S_+)-\mathrm{ch}_2(S_-)
                         =c_2(W)-c_2(U^\vee)=\pm\eta.
$$
必要时交换两份记号以取正。

现取实际丛
$$
 \mathcal F=(A\boxtimes S_+)\oplus(B\boxtimes S_-)
     \oplus\operatorname{pr}_Q^*(S_+(1)\oplus S_-(1))^{\oplus R}.
$$
它秩 $8R=16s$。由 (3) 甚至在 $X\times Q$ 的整群中有
$$
        [\mathcal F]=8R[\mathcal O]+
            \big([\mathcal O_X(a)]\beta\big)\boxtimes([S_+]-[S_-]).
$$
限制到 $D$ 后第二项严格为零，取读数则恰给 $qy$。这就证明了 (1)。

## 三　所有光滑平面二次曲线以及二层复标量

$S|_C$ 是秩二负二次的平凡丛子丛。若有非零截面，则 $C$ 的全部二维空间包含同一个固定非零向量，故 $C$ 位于第一族一张极大平面内。这张平面与光滑 $D$ 至多相交成一条直线，矛盾。故 $S|_C=\mathcal O_{\mathbf P^1}(-1)^2$。$S(1)|_C$ 则为 $\mathcal O(1)^2$，得 (2)。$S$ 为算术 Cohen–Macaulay 丛也可直接由 $0\to S\to\mathcal O_D^4\to S(1)\to0$ 核对。确实，$H^0(S)=0$，且 $H^0(S(-l))=0$ 对 $l\ge0$。由该列 $H^1(S(q))=0$ 对 $q\le-1$。$S^\vee=S(1)$ 与 $K_D=\mathcal O(-3)$ 及对偶得 $H^2(S(q))=0$ 对 $q\ge-1$。同一列的中间同构 $H^1(S(q+1))\cong H^2(S(q))$ 再补齐两旁。

在 $2D$ 上有态射 $u_\lambda$，将法向齐次坐标 $t$ 送到 $\lambda t$，其余不变，$\lambda$ 为任意复数。因为 $t^2=0$，确实保持二次方程且在约化层恒等。普通微分限系数到 $D$ 后，反号恰为含一枚 $dt$ 的部分，故 $u_\lambda$ 将这份读数乘 $\lambda$。先取一组 $A^p(X)$ 的有理基，逐项用 (1) 并以此吸收任意复系数，最后直接和，即得题头的二层结论。

本页从有理代数输入出发，故不能凭 (1) 倒推未知霍奇类必有这种实现。反向需排除非代数方向仍能由其它纤维小分裂的丛实现的可能性。
