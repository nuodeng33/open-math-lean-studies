# 半相对反典范可避开曲线次数的因子，边界修正仍须处理

这是配合 [带标点评价](./contact-stretch.md) 的独立手证引理。首先给光滑直线束版本，再给真正有不定性的精确余项。记 $O=\mathbf Z_{(\ell)}$，$\ell$ 为奇素数。以下上同调均取无挠商。设 $Y$ 是光滑射影三维簇，$H^5(Y,\mathbf Q)=0$。$C$ 为光滑射影曲线。

## 一　无不定性的版本

令 $\pi:M\to B$ 为光滑射影三维簇上的光滑圆锥曲线族，$e:M\to Y$ 为态射，且按此族的一般纤维为非常值。置 $\xi=c_1(T_{M/B})/2$。则
$$
       \xi^2=\pi^*\delta\quad
        \left(\delta\in \operatorname{im}\mathrm{CH}^2(B)_O\right).
$$
确实 $\xi$ 在每纤维次数一，故有 Leray–Hirsch 分解；$\pi_*(\xi^2)=0$，可用结构群 $\mathrm{PGL}_2$ 的伴随三维表示所得秩三丛。具体 $R=\pi_* T_{M/B}$，行列式平凡，因为 $\mathrm{PGL}_2$ 无非平凡代数特征。相对反典范嵌入给一张光滑二次曲面纤维的模型，在 $\mathbf P(R^\vee)$ 里由标准不变二次式给出，故其类为超平面的两倍。由投影公式得 $\pi_* \xi^2=0$。最后 $\delta=\pi_*\xi^3$ 给所需代数性。

对 $\alpha\in H^3(Y,O)$ 写
$$
 e^*\alpha=\pi^*A_\alpha+\xi\,\pi^*B_\alpha,\qquad
 e^*h=\pi^*c+d\xi ,
$$
其中 $h$ 为很丰沛除子，$d>0$，两箭头 $A_\alpha=\pi_*(\xi e^*\alpha)$、$B_\alpha=\pi_*e^*\alpha$ 分别到 $H^3(B)$、$H^1(B)$，都由 $O$ 上实际对应给出。由于 $h\alpha=0$，
$$
       c A_\alpha+d\delta B_\alpha=0,\qquad
       d A_\alpha+c B_\alpha=0 .                                    \tag{1}
$$
用前式对 $\beta$，后式对 $\alpha$，给
$$
                d A_\alpha A_\beta=d\delta B_\alpha B_\beta .
$$
无挠商中可直接消掉 $d$，只在等号两侧同乘同一整数后约去。置 $e_*\xi=N[Y]$。由投影公式得
$$
        N\int_Y\alpha\beta=
         \int_B(A_\alpha A_\beta+\delta B_\alpha B_\beta)
             = 2\int_B\delta B_\alpha B_\beta .                     \tag{2}
$$
因而 $N\cdot I$ 在三次层由 $Y\to B\to Y$ 的两份对应实现，中间只用一次层和乘 $\delta$。记 $K=\pi_*e^*$，确切地是 $2K^\top\delta K$。

特别地，$H^3(Y)\otimes H^1(C)$ 上的整霍奇类乘 $N$ 后整代数（系数 $O$），因为经 $K$ 的像是整除子类。无需 $d$ 为单位。

同样可在 $Y=X/G$ 上使用，其中 $X$ 光滑三维，$G$ 有限有效且 $|G|$ 在 $O$ 可逆，几何结论只在 $X$ 上的 $G$ 不变片断言。在 $O$ 上有限商拉回识别到不变量，交型比较只差 $|G|$，顶类和 $Y$ 的基本类照常配对。在需要以实际代数对应从 $X$ 取回 $e^*$ 时，对 $M\times_Y X$ 取支配 $M$ 的分量总和，解消后依投影公式再除 $|G|$。假设 $e$ 占优即可。反向转置也只差群阶。特别 $X=F_5(35)$、$G$ 取对应五字的核时 $H^5(Y)=0$。

## 二　不定性的精确余项

若只有占优有理映射，设 $b:\widehat M\to M$ 为一串光滑中心吹起，$\hat e:\widehat M\to Y$为实际消解。沿 $b^*\pi^*$ 和 $b^*$ 略去拉回符号，写为正交分解
$$
      \hat e^*\alpha=A_\alpha+\xi B_\alpha+E_\alpha,\qquad
      \hat e^*h=c+d\xi+F,\qquad b_*E_\alpha=b_*F=0.
$$
这时 $A_\alpha,B_\alpha$ 按 $b_* \hat e^*$ 定义，$\hat e_*\xi=N[Y]$。

记 $P_\alpha=\pi_* b_*(FE_\alpha)$，$Q_\alpha=\pi_* b_*(\xi FE_\alpha)$。将 $\hat e^*(h\alpha)=0$ 推回 $M$，得
$$
   c A_\alpha+d\delta B_\alpha+Q_\alpha=0,\qquad
   d A_\alpha+c B_\alpha+P_\alpha=0.
$$
故
$$
\begin{aligned}
 N\int_Y\alpha\beta &=
  2\int_B\delta B_\alpha B_\beta+\int_{\widehat M}\xi E_\alpha E_\beta
                         + \frac{1}{d}\mathcal R(\alpha,\beta),\\
 \mathcal R(\alpha,\beta)&=
             \int_B(B_\alpha Q_\beta-P_\alpha A_\beta).
\end{aligned}                                                       \tag{3}
$$
符号固定为 $\alpha$ 的像放在 $\beta$ 的像之前。第二项通过吹起中心的 $H^1$ 因子，故在配曲线处理霍奇类时可用整除子实现。余项 $\mathcal R$ 本身也通过一次层，但**还要除 $d$**。例如 $d=21$ 时就需处理三。在 (3) 中可以换用倒掉 $G$ 后的任一除子，所得 $d$ 等于该除子在泛曲线上次数。若某一除子给 $\ell$ 进单位 $d$，便可使用此式。

上述计算不能自动用于第 91 页。须先核对 unpointed 模型、$\xi$ 沿退化曲线的次数，以及余项精确三整除性。特别在有理式里已经整除，并不能直接推出它也在整代数对应的像里整除。
