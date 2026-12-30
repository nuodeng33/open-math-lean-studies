# 七十二秩分解的三秩因子具有两步线过滤

接 [六秩全扩张](kummer-three-six.md) 与 [三秩取等](kummer-three-eight.md)。这里取 $k=1$。按前稿记 $M=\mathcal O_X(jD_B)$，$N_v=\pi_*p^*P_v$，以及
$$
 G=(1,\nu)^*\widehat{\mathcal F},\qquad
       \nu=\operatorname{diag}(1+\mathrm i,-1+\mathrm i).
$$
取任一非零二挠特征 $\chi$，选
$$
        Z=\tfrac14\sum_a\chi(a)E_a,\qquad
        L=-3e+Z=-2jD_B+\tfrac12\sum_{\chi(a)=1}E_a .
$$
也用 $L$ 表相应的线。最后一项整，由六秩全扩张第二节可见。设
$$
        D=R^1\!\int_X G_{x-y}G_{x+y}L
                    =\bigoplus_{i=1}^8 V_i\boxtimes V_i .
$$
记 $U=D_C$，$U^2=-2$。结论如下。

* 每个 $V_i$ 在 $C$ 本身就有一条首类 $-4U$ 的线子丛，商为两条首类 $2U$ 的线之和。
## 一　一次积分的子丛和商丛

三秩取等公式中 $Q_1=\mathcal O_X$，故只需分析
$$
       E=R^1\!\int_X G_{2x}L=\bigoplus_i\bigwedge^2 V_i .
$$
将实际参数 $2\nu x$ 用 $P_{L_C}$ 识别为 $\eta$，设 $z=-\hat f\eta$，从而 $v=\phi_{L_B}(z)$。因 $\phi_{L_C}$ 是对角 $(1,-1)$，直接有
$$
                 \eta^*U=8U,\qquad z^*D_B=24U .
$$
这里 $\eta$ 与 $z$ 都作由 $x$ 给出的映射。记 $\mathscr W_m(z)$ 为
$$
         R^1\!\int_{s\in B} L_B^{-m}(s)P_{L_B}(s,z),\quad m>0 .
$$
这是秩 $m^2$ 的丛。六秩全扩张式 (1) 的公共线恰为 $L_C^{-1}(\eta)$，这是将子端 $L_C^{-1}(fs+\eta)$ 展开所得。商端的 $W_\eta$ 除去此线后与 $\operatorname{Ext}^1(M,N_v)$ 自然同构，作为族就是 $\mathscr W_2(z)$，因扩张类给逐点可逆的矩阵。

乘 $L$ 后 $M L$ 在 $X$ 上只有一次上同调、维数二。确实平方负八，零次及二次消失可沿吹起双覆盖拉回再由 $p$ 积分，分别用 $L_B^{-2}$ 或 $L_B^2$ 的平坦扭没有截面。$N_v L$ 的总积分由投影公式改写为 $\mathscr W_4(z+z_0)$ 的一次项，$z_0$ 是固定二挠点。这里
$$
 \pi^*\mathcal O_X\left(\tfrac12\sum_{\chi(a)=1} E_a\right)
        = p^*P_{L_B}(\cdot,z_0)\otimes
                         \mathcal O\left(\sum_{\chi(a)=1}F_a\right)
$$
由两边平方相同及吹起的 Picard 群即得。沿 $p$ 推 $\mathcal O(\sum F_a)$ 为结构层且无高次，因每个新增的曲线商是 $\mathcal O_{\mathbb P^1}(-1)$。故有普通短正合列
$$
 0\to L_C^{-1}(\eta)\mathscr W_4(z+z_0)
  \longrightarrow E
  \longrightarrow L_C^{-1}(\eta)\mathscr W_2(z)^{\oplus2}\to0 .
                                                               \tag{1}
$$

## 二　实际行列式给整数斜率

沿 $[m]$ 拉回 $\mathscr W_m$，由 $L_B^{-m}(s)P_{L_B}(s,mt)=L_B^{-m}(s-t)L_B^m(t)$，得到同一条 $L_B^m$ 的 $m^2$ 份直和。平移自变量只须同时平移此线，因此它是射影平坦丛，每秩首类为 $D_B/m$。在 (1) 上做共同的 $[4]$ 拉回后，两端均为同线的多份直和，撤去拉回倍数的每秩首类为
$$
                  -8U+24U/4=-2U,\qquad -8U+24U/2=4U .
$$
此二类已整，故两端在 $C$ 本身各为平坦扭转的线之和。确实先扭去该整线，有限等源上就成为同一平坦线的直和。平坦线可从底的 Picard 零分量拉回，再扭掉后用有限阿贝尔覆盖的特征分解。

所有子端到商端的 Hom 为零，因 $6U$ 垂直标准丰沛类且非零。于是每个 $E$ 的直和投影保持 (1) 子端并诱导商端投影。其在任一端的像仍为相应数值类的线之和。$\bigwedge^2 V_i$ 秩三、首类零，迫使子端取两条 $-2U$，商端取一条 $4U$。由 $\bigwedge^2V_i=V_i^\vee\det V_i$，得结论。该子线 $A_i\subset V_i$ 在所有这类平移扭转同构下天然保持，仍因 $6U$ 位置的 Hom 为零。


由此每个 $V_i$ 都没有非平凡平坦自扭。若有 $V_i\simeq V_i\otimes P$，则必须把唯一的上述子线送到扭后的子线，故 $P$ 平凡。这里的稳定性使用 $T_C-\delta U$，实际子线次数严格负。
