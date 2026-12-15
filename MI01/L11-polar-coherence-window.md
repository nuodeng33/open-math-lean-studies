# L11：部分迹对偶的统一符号界与严格极值的相干窗

**结论概要。** 对所有 $1<p<2$、任意列数和相容有限复矩形块，记 $T=[F_1\ \cdots\ F_n]$，$F_j=(A_j;B_j)$，$a_j=\|A_j\|_p,b_j=\|B_j\|_p$。对任意列分划 $I\sqcup J$ 以及 $u,v\ge0,\ u^2+v^2=1$，
$$
 \boxed{\quad
 \|T\|_p^p\ge u^{2-p}\Big(\sum_{j\in I}a_j^2\Big)^{p/2}
  +v^{2-p}\Big(\sum_{j\in I}b_j^2\Big)^{p/2}
  +\Big(\sum_{j\in J}(v a_j-u b_j)^2\Big)^{p/2}.\quad}\tag{1}
$$
可完全独立地选择 $I,J$ 和 $u,v$，但不在同一组内为每列另取这两个系数。更重要的是 §1 的逐列有符号椭圆估计及 §3 的严格最坏点限窗，两者保留了非对角部分迹的同一个实参数。在正列与非正梯度列共存的严格最坏点，真实相干值**严格低于**标量相干值，差额又被每条正列相对首谱线的偏角平方控制。

方法参考 [Ma 的椭圆覆盖稿](https://doi.org/10.5281/zenodo.24859135) §1 与 §15 的 $p=1$ 部分迹、异号测试；以下分数幂证明自行给出。未宣称首创，未 Lean；(1) 不是原猜想，且下面的有符号测试并不覆盖任意正梯度列。

## 1. 同一相干参数下的逐列测试

置 $s=p/2,\ \alpha=(2-p)/p\in(0,1),\ q=p/(p-1)$。令 $P\succeq0$ 是两块行空间上的任意阵，$R=P^\alpha$，并记
$$
     x=\operatorname{tr}P_{11},\quad y=\operatorname{tr}P_{22},
     \quad Z=\|P_{12}\|_1,\qquad H_z=\begin{pmatrix}x&z\\z&y\end{pmatrix}
             \quad(0\le z\le Z).
$$
对 $\operatorname{ran}F\subseteq\operatorname{ran}P$ 的任意单列 $F=(A;B)$，写 $c=(a,b)^t=(\|A\|_p,\|B\|_p)^t$，
$E=\operatorname{tr}R^\dagger FF^*$，$\dagger$ 是支撑逆。则：

1. 若实向量 $d$ 两项异号或含零，则
$$
                         (d^t c)^2\le E\, d^t H_z^\alpha d \quad(0\le z\le Z).\tag{2}
$$
故 $H_z\succ0$ 且 $H_z^{-\alpha}c$ 含非正项时，有 $E\ge c^t H_z^{-\alpha}c$。这里 $c=0$ 直接成立；否则 $c^t H_z^{-\alpha}c>0$ 保证另一个分量为正。
2. 若 $d_1,d_2\ge0$，则对每个 $\theta>0$，
$$
      (d^tc)^2\le E\big[d_1^2(x+\theta Z)^\alpha+d_2^2(y+Z/\theta)^\alpha\big],
 \qquad E\ge\frac{a^2}{(x+\theta Z)^\alpha}+
            \frac{b^2}{(y+Z/\theta)^\alpha}.\tag{3}
$$
零行造成的 $0/0$ 按零解读。注意 (3) 使用的是 $Z$，不是任意较小的 $z$。

**证明 (2)。** 补零使两行等维并作块行酉变换使 $P_{12}=P_{21}\succeq0$（极分解）。再允许向每行直和一份同维零空间。若 $Z>0$，在第二行的旧、新空间之间作余弦为 $z/Z$ 的标量正交旋转。于是 $P$ 对内部空间的部分迹恰为 $H_z$。若 $Z=0$ 不旋转。变换 $P$ 时同步变换 $F$，不改变 $a,b,E$。设 $L=(d_1 I,d_2 I)$。反三角及 Schatten Hölder 给
$$
 |d^tc|\le\|LF\|_p
 \le\|L R^{1/2}\|_{2/\alpha}\,\|R^{\dagger/2}F\|_2 .
$$
用到 $1/p=\alpha/2+1/2$ 和像空间条件。现证
$$
                   \|L P^\alpha L^*\|_{1/\alpha}\le d^t H_z^\alpha d. \tag{4}
$$
对任意 $X\succeq0,\ \|X\|_{1/(1-\alpha)}=1$，在 $X$ 的谱基 $e_k$ 中取 $P$ 的二阶压缩 $P_k=(I_2\otimes e_k)^*P(I_2\otimes e_k)$，于是 $\sum P_k=H_z$。由分数幂的压缩凹性，
$$
 \operatorname{tr}X L P^\alpha L^*
      \le d^t\left(\sum_k\lambda_k P_k^\alpha\right)d
      \le d^t H_z^\alpha d,
$$
其中 $\lambda_k$ 为 $X$ 的谱值。第二步以 $\lambda_k^{1/(1-\alpha)}$ 为概率权重，对 $P_k/\lambda_k^{1/(1-\alpha)}$ 作算子凹 Jensen，零项舍去后用单调性。压缩凹性及单调性可由 $t/(t+\lambda)$ 的正积分和 Schur 补逆序得到。取上确界即证 (4)，从而得 (2)。**(4) 对任意 $d$ 成立，但转到 (2) 需要反三角，不能把两个正号直接代入。**

**证明 (3)。** 保留极分解后的基，不作余弦旋转，记 $K=P_{12}\succeq0$。有
$$
 P\preceq\operatorname{diag}(P_{11}+\theta K,P_{22}+K/\theta)=D .
$$
因为差为 $\binom{\sqrt\theta}{-1/\sqrt\theta}(\sqrt\theta,-1/\sqrt\theta)\otimes K$。故 $R\preceq D^\alpha$。取 $A,B$ 各自单位 Schatten $q$ 对偶支撑 $W_i$，令 $U=(d_1W_1;d_2W_2)$。配方或 Cauchy–Schwarz 给
$$
 (d^tc)^2=(\operatorname{Re\,tr}U^*F)^2\le E\,\operatorname{tr}R UU^*
 \le E\sum_i d_i^2\operatorname{tr}D_{ii}^\alpha W_iW_i^*
 \le E\sum_i d_i^2(\operatorname{tr}D_{ii})^\alpha ,
$$
末步用 $q/2=1/(1-\alpha)$。优化 $d_i$ 即得 (3)。这一步允许两个独立的支撑，与 (2) 所用的共同压缩不同。

## 2. 对同一整表分摊预算

取 $P=(TT^*)^s$，则 $\operatorname{tr}P=\|T\|_p^p$，$R^\dagger=(TT^*)^{s-1}$ 在支撑上，$\sum_j E_j=\operatorname{tr}P$。先设 $u,v>0$。在 $I$ 用 (3) 取 $\theta=v/u$；在 $J$ 用 (2) 取 $d=(v,-u)^t$、$z=Z$，又由标量 Jensen $d^t H_Z^\alpha d\le(d^t H_Zd)^\alpha$。记
$$
      L_1=x+(v/u)Z,\quad L_2=y+(u/v)Z,\quad L_3=v^2 x+u^2 y-2uv Z .
$$
则 $u^2L_1+v^2L_2+L_3=x+y=\operatorname{tr}P$。设 $h_1=\sum_I a_j^2,\ h_2=\sum_I b_j^2,\ h_3=\sum_J(v a_j-u b_j)^2$，则
$$
              \operatorname{tr}P\ge\sum_{i=1}^3 h_i/L_i^\alpha .
$$
零分母必有对应分子为零，由原始 (2)、(3) 可见。以 $\lambda_i=u^2,v^2,1$ 分别作权，利用 $\alpha s=1-s$，
$$
 \sum_i \lambda_i^{1-s} h_i^s
   \le \Big(\sum_i\lambda_i L_i\Big)^{1-s}
       \Big(\sum_i h_i/L_i^\alpha\Big)^s
   \le\operatorname{tr}P .
$$
即为 (1)。容许 $u=0$ 或 $v=0$ 由连续性。取 $J=\varnothing$ 并优化 $u,v$ 可还原 Frobenius 下界；标量列都沿 $(u,v)$ 时取等。非空 $J$ 可提取方向偏差。例如两列为 $(u,v)^t$ 和 $(\varepsilon,0)^t$，(1) 给 $1+(v\varepsilon)^p$，与标量压缩的 $p$ 次幂相差 $O(\varepsilon^2)$，这不是一般的精确相等。

## 3. 含签列严格最坏点的相干窗

沿用 L05 删去零列的约定。采用 [L05](L05-three-ray-lower-bound.md) §1–2 的**未正则化全局**最坏点，固定两块行的有限输出维数上限，列数和列宽任意。以下另取归一：$C=(c_j)$ 的首奇异值为 $1$，次奇异值 $0<r<1$，取首左单位奇异向量 $h=(u,v)^t$，另一条为 $k=(v,-u)^t$。由 $CC^t$ 正定且非对角严格正，$u,v>0$。记
$$
 S=(CC^t)^s=hh^t+\mu kk^t=\begin{pmatrix}x&Z_0\\ Z_0&y\end{pmatrix},
 \quad \mu=r^p,\quad\tau=\mu^\alpha,\qquad
 \lambda=\frac{\|T\|_p^p}{\|C\|_p^p}<1,\quad
 \gamma=\lambda^{1/s},\qquad P=(TT^*)^s/\lambda .
$$
取 $Z=\|P_{12}\|_1$。最坏点对一整行伸缩作实微分给 $\operatorname{tr}P_{ii}=S_{ii}$。确实在 $T\mapsto e^{tE_i}T$ 下原迹幂的导数是 $p\operatorname{tr}E_i(TT^*)^s$，压缩表同步按行伸缩；$E_i$ 是该行投影。沿同一方式伸缩第 $j$ 列得到
$$
 \operatorname{tr}(P^\alpha)^\dagger F_jF_j^*
        =\lambda^{1+\alpha}\,c_j^tS^{-\alpha}c_j
        =\gamma\,d_j^t S^\alpha d_j,\qquad d_j=S^{-\alpha}c_j=J_p(C)_j .
 \tag{5}
$$
这里 $1+\alpha=1/s$，且 $p>1$ 时整体 Schatten 幂可微，零块伸缩仍为零，奇异总 Gram 按支撑处理。

若至少一列 $d_j$ 含非正分量，必有
$$
                               Z< Z_0. \tag{6}
$$
否则取 $z=Z_0$，$H_z=S$，用 (2) 与 (5) 即矛盾。令 $\Delta=Z_0-Z>0$。写 $d_j=h X_j+k Y_j$，则每个正列均有
$$
 \boxed{\quad
  (\gamma^{-1}-1)(X_j^2+\tau Y_j^2)
     +\alpha\Delta\big((v/u)d_{1j}^2+(u/v)d_{2j}^2\big)
                    \le(1-\tau)Y_j^2 .
 \quad}\tag{7}
$$
确实 (3) 取 $\theta=v/u$ 给分母上界 $d_{1j}^2(1-(v/u)\Delta)^\alpha+d_{2j}^2(1-(u/v)\Delta)^\alpha$，再用 $(1-z)^\alpha\le1-\alpha z$ 和 (5) 即得。故严格最坏点的正列不能恰沿首谱线，且每一条都会给 $\Delta$ 上界。

每个含非正项的 $d_j$ 还须满足
$$
 \boxed{\quad
 (\gamma^{-1}-1)(X_j^2+\tau Y_j^2)\le-\Delta\left[
    2uv\alpha(X_j^2-\mu^{\alpha-1}Y_j^2)
    +2(v^2-u^2)\frac{1-\tau}{1-\mu} X_jY_j\right].
 \quad}\tag{8}
$$
事实上用 (2) 在 $z=Z$，再用算子凹性把 $d_j^tH_z^\alpha d_j$ 放在其 $Z_0$ 处的切线下。基点 $S\succ0$，在 $h,k$ 谱基，非对角参数 $z$ 的导数矩阵对角项为 $2uv,-2uv$，另两项为 $v^2-u^2$；乘对应的分数幂差商即为方括号。结合 (5) 得 (8)。特别 $\mu^{\alpha-1}=r^{-2(p-1)}$，没有把它误写成 $r^{-p}$。

**范围。** (2) 仅对两项异号或含零的测试方向转为有效投影下界。尚未证明同一个 $H_z^\alpha$ 能覆盖全部正方向；(7)、(8) 是含签列的必要窗口，不是其不可能性的证明。所有不等式均允许总 Gram 奇异，未将支持逆作任意非支持方向的普通逆。
