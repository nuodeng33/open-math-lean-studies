# R04c：短行趋轴时的带权共同极分解和模谱锚

**范围。** 本稿是严格极小点的形状估计，不单独排除该极小点。它适用于近 $3/2$ 的带符号下界，包括奇异总 Gram、负梯度对应零槽。仅在以下角度范围使用；没有对任意实际输入断言同样的稳定性。

取 $3/2\le p\le8/5$，写
$$
 \alpha=(2-p)/p,\quad t=1/\alpha\in[3,4],\quad K=t-1,\quad
 q=2/(1-\alpha),\quad s=q/2=t/K.
$$
取 [L12a](L12a-near-rank-one-contacts.md) 的未正则严格下界全局最坏点，令 $C=C_p(T)$ 首奇异值为一、次奇异值为 $r$，首左单位向量 $h=(u,v)^\top$，交换行使 $u\ge v>0$；$w=(v,-u)^\top$。写
$$
 b=r^{2-p},\quad \sigma=r^{p-1}=b^{K/2},\quad \mu=r^p=b^t,\quad
 S=(CC^\top)^{p/2}=hh^\top+\mu ww^\top,\quad H=S^\alpha,\quad R=H^K,
$$
$$
 \lambda=\|T\|_p^p/\|C\|_p^p,\quad \gamma=\lambda^{2/p}<1,\qquad
 P=(TT^*)^{p/2}/\lambda,\quad W=P^\alpha,\quad X=W^K .
$$
用第一行投影 $\Pi$ 定义
$$
 \mathcal C(B)=\operatorname{tr}\Pi B(I-\Pi) B^K,\qquad
 \Delta=\mathcal C(W)-\mathcal C(H)>0 .
$$
则对每个固定 $d>0$，在 $b$ 充分小且 $v\ge d b^{t/2}$ 时，两行补零、各自作酉变换后，存在 $Z\succeq0,\ \operatorname{tr} Z^2=1$ 使
$$
        \boxed{\ \|\sqrt P-\sqrt S\otimes Z\|_2^2
                           \lesssim_d \frac{\sigma^2}{v^2}\Delta .\ }\tag{1}
$$
特别当 $v/\sigma\to\infty$，右边为 $o(\Delta)$，没有隐藏的主轴离短行轴距离下限。这里 $\|\cdot\|_2$ 为 Hilbert–Schmidt 范数。若改用 [L05](L05-three-ray-lower-bound.md) 的迹一归一化，$P,S$ 同除 $1+\mu$，$\Delta$ 也同除 $1+\mu$，(1) 不变。经典证明，未 Lean。

## 1. 带权共同极分解

先不要求极值性质。保持 $u\ge v>0$ 和指数范围，按 [L12](L12-polar-stability.md) 的极分解规范使 $P_{12}=P_{21}\succeq0$。取任意两个同阶复方阵 $U_1,U_2$，置
$$
 A=h^\top Ph,\quad B=w^\top Pw,\quad Y=A^{1/q},\quad E_0=(B-c v^2 A)_+,\quad E=\operatorname{tr}E_0,
 \qquad c=1/100,
$$
$$
 U=(uU_1;vU_2),\quad G=\alpha\operatorname{tr}A+(1-\alpha)
       \sum_i h_i^2\|U_i\|_q^q-\operatorname{tr}WUU^* .
$$
则有共同右酉变换（下文直接吸收到 $U_i$）使
$$
 \begin{split}
 &\operatorname{tr}A-\operatorname{tr}A^{1-\alpha}h^\top W h\\
 &\quad+\sum_i h_i^2\left[b_Y(U_i)+\|(U_i U_i^*)^{s/2}-\sqrt A\|_2^2
      +\operatorname{tr}D_i^\alpha (U_i-Y)(U_i-Y)^*\right]\lesssim G+E, \tag{2}
 \end{split}
$$
其中 $b_Y(U)=\|U\|_q^q-\operatorname{tr}Y^q-q\operatorname{Re\,tr}Y^{q-1}(U-Y)$，
$$
 D_1=P_{11}+(v/u)P_{12},\quad D_2=P_{22}+(u/v)P_{12},\qquad L=P_{12}/(uv).
$$
与 L12 的关键区别是常数绝对一致到 $v\downarrow0$，左侧保留行权。下面给出每处权损失。

写 $D=D_1\oplus D_2$，则 $D-P=ww^\top\otimes L$，
$$
 A=u^2D_1+v^2D_2,\quad B=v^2D_1+u^2D_2-L,\quad h^\top Pw=uv(D_1-D_2).
$$
由 $P\succeq0$ 的二次型 Cauchy 有
$$
 \pm(D_1-D_2)\preceq A/4+B/(u^2v^2)
 \preceq (1/4+2c)A+2 E_0/v^2.
$$
因 $L=A-(u^2-v^2)(D_1-D_2)-B$，故
$$
 L\succeq A/2-3E_0/v^2,\qquad D_i\preceq 2 A+2E_0/v^2.
 \tag{3}
$$
并有 $L\preceq D_1/v^2,\ L\preceq D_2/u^2$。不能径直把 $D_2$ 当成有绝对常数的 $A$ 倍。

作极分解 $U_i=M_i^{1/q}V_i$，$M_i=(U_iU_i^*)^s$，$V_i$ 为酉。L12 §1 的正亏量分拆给
$$
 \sum_i h_i^2\|\sqrt{D_i}-\sqrt{M_i}\|_2^2+
 \operatorname{tr}U^*(D^\alpha-P^\alpha)U\lesssim G.
$$
其下一步 resolvent 估计中保留系数 $u^2v^2$，得
$$
 \int_0^\infty z^\alpha\|L^{1/2}[(D_1+z)^{-1}U_1-(D_2+z)^{-1}U_2]\|_2^2\,dz
 \lesssim G/v^2 .
$$
令 $f_z(x)=x^{1/q}/(x+z)$，$K_z=f_z(D_1)V_1-f_z(D_2)V_2$。把 $U_i$ 换成 $D_i^{1/q}V_i$ 时，积分的第 $i$ 项平方改变量至多为
$$
 \frac{C}{h_{3-i}^2}\operatorname{tr}D_i^\alpha(M_i^{1/q}-D_i^{1/q})^2
 \lesssim\frac{G}{h_{3-i}^2h_i^2}\lesssim G/v^2 .
$$
且 $\int z^\alpha K_zK_z^*\,dz\preceq C I$，故 (3) 给
$$
   \int z^\alpha\operatorname{tr}D_i K_zK_z^*\,dz
         +\int z^\alpha\operatorname{tr}A K_zK_z^*\,dz\lesssim(G+E)/v^2 .
$$
按 L12 §2 两谱基相关系数的计算，
$$
 \|\sqrt{D_1}-\sqrt{D_2}\|_2^2+
 \sum_i\operatorname{tr}D_i(V_1-V_2)(V_1-V_2)^*
                                  \lesssim (G+E)/v^2. \tag{4}
$$
其中单零谱对也不多损一次 $v^{-2}$：在任一 $D_i$ 的核上 $L$ 消失，故压缩 (3) 得 $A\preceq6E_0/v^2$，再用 (3) 的第二式即可。相关核及各谱对比较的指数一致性同 [R04b](R04b-lower-short-row-reduction.md) §3。

由平方根算子凹性，$\sum_i h_i^2\|\sqrt{D_i}-\sqrt A\|_2^2\le 2u^2v^2\|\sqrt{D_1}-\sqrt{D_2}\|_2^2$（展开左侧，以 $u^2\sqrt{D_1}+v^2\sqrt{D_2}\preceq\sqrt A$ 代入负交叉项）。取共同右酉 $V_1^*$，只有第二行需支付相位差，其权恰 $v^2$。对 $F=A,D_i$，
$$
 b_{F^{1/q}}(M_i^{1/q}V_iV_1^*)\lesssim
  \|\sqrt{M_i}-\sqrt F\|_2^2+
  \operatorname{tr}F(V_i-V_1)(V_i-V_1)^*
$$
由 L12 §2 末段的带权 Cauchy 直接得出。故 (2) 的加权和受控；最后一项使用 $D_i^{1/q}$ 处的左 Gram 切线，分别作用于已旋转的 $U_i$ 与 $Y$ 后按平方三角相加。由 $P^\alpha\preceq D^\alpha$，这也控制 $\operatorname{tr}W(U-h\otimes Y)(U-h\otimes Y)^*$。因此 L12 §3 在 $h\otimes Y$ 展开的余项和一次项原样受控（一次项只用输入侧 Gram 切线），给 (2) 首项。证明未使用 $P$ 或任何槽满秩。

## 2. $v\ge C_0\sigma$ 时的真实锚与横向闭合

现在回到极值。按 L12a (1)–(2)，用 $d_j=H^{-1}c_j=x_j(h+e_j w)$ 表示各梯度列，有
$$
 \sum x_j^2=1,\quad \sum x_j^2 e_j^2=\sigma^2,\qquad
 M_j=\gamma^{-1}H-\ell_j(w-e_j h)(w-e_j h)^\top,\quad
 0\le\ell_j\le b/\gamma .
$$
此处 $M_j$ 指两行的实际接触矩阵，不是 §1 的单槽密度。由 L05 (4)–(7) 换归一有
$$
 \Delta=\gamma\sum_j x_j^2\ell_j(v-u e_j)^2(u+v e_j)^2,\qquad \gamma\ge1/2 .
 \tag{5}
$$
后一下界由 [R04](R04-lower-interior.md) §1。取 $C_0\ge8$，在 $|e_j|\le2\sigma$ 的总 $x_j^2$ 质量至少 $3/4$ 上两个分量都严格正，故存在这样的锚列 $i$，$\ell_i\lesssim\Delta/v^2$。选其两个单位对偶形状为 §1 的 $U_1,U_2$。

设 $a=\operatorname{tr}A=1-\delta,\ m=\operatorname{tr}B=\mu+\delta$，其中 $\delta\ge0$ 由 [L11](L11-polar-coherence-window.md) 的相干上界或 L12a §2。按 L12a (3)–(4)，注意此处 $|e_i|\le2\sigma$，得
$$
 G+\gamma^{-1}-1+\alpha\delta\le4\sigma^2\ell_i,\qquad
 \mu\le m\lesssim\mu,\qquad m^\alpha-b\le4\ell_i .
 \tag{6}
$$
令 $F=A/a,\ Z=\sqrt F,\ Y_0=F^{1/q}$，以及
$$
 A_*=a^\alpha-\operatorname{tr}F^{1-\alpha}h^\top W h,\quad
 B_*=m^\alpha-\operatorname{tr}F^{1-\alpha}w^\top W w .
$$
由 L12a (5) 的双谱基估计（无 $u,v$ 损失），
$$
 E\lesssim m^{1-\alpha}B_*\lesssim\sigma^2 B_* ,
$$
因为在 $E_0$ 的支撑投影 $J$ 上
$\operatorname{tr} JB\le2m\operatorname{tr} JF+C m^{1-\alpha}B_*$，
而 $2m/(a c v^2)\lesssim b/C_0^2$ 可吸收。由 (2) 得
$$
 A_*+\sum_{j=1}^2 h_j^2\left[b_{Y_0}(U_j)+
 \operatorname{tr} D_j^\alpha(U_j-Y_0)(U_j-Y_0)^*\right]
            \lesssim \sigma^2(\ell_i+B_*).                         \tag{7}
$$
此处及以下右侧的 $\ell_i$ 总指选定的锚列，不随左侧行指标求和。将 $Y$ 改为 $Y_0$ 时，$b_Y(U_i)\ge a^{1-1/q}b_{Y_0}(U_i)$，且平方项另增 $O(\delta^2)$，因为 $\sum h_i^2\operatorname{tr}D_i=a$ 及 Hölder。

把 (7) 的行权从 $h_i^2$ 改成 $w_i^2$，至多损失 $1/v^2$，记 $D'=\sigma^2(\ell_i+B_*)/v^2$。以 $w\otimes Y_0$ 为中心按 L12a (7) 展开：
$$
  b/\gamma-\ell_i=w^\top M_i w
  =m^\alpha-B_*+O\left(D'+\sqrt{m^\alpha B_*D'}\right).
$$
二次项正是 (7) 的 $D_i^\alpha$ 权控制，一次余项用 L12a (5) 的双谱基估计与右 Gram 切线。于是
$$
 B_*\le5\ell_i+C[(\sigma/v)^2+(\sigma/v)\sqrt b](\ell_i+B_*) .
$$
选绝对 $C_0$ 足够大，得 $B_*\lesssim\ell_i,\ A_*\lesssim\sigma^2\ell_i$。再次使用 L12a (5) 两个方向的平方根估计，
$$
 \|\sqrt P-(\sqrt a\,hh^\top+\sqrt m\,ww^\top)\otimes Z\|_2^2
     \lesssim A_*+m^{1-\alpha}B_*\lesssim \sigma^2\ell_i .
$$
将 $a,m$ 改回 $1,\mu$ 另损至多 $2\delta$，由 (5)–(6) 得 (1)。

## 3. $d b^{t/2}\le v\le C_0\sigma$ 时的中间角

这一段无需带权极分解。写 $D=R_{22}=v^2+u^2\sigma^2\asymp\sigma^2$，有 $R_{12}\asymp v$。在严格双正梯度列中，按 $z_j=(d_j)_2/(d_j)_1\in[c'v,C'D/v]$ 筛选，保留的交叉质量至少 $R_{12}/2$；因为去掉的小斜率和大斜率正交叉总量至多 $c'v R_{11}+v/C'$，而负交叉无助于总和。由 (5)，有一保留列满足
$$
 \gamma^{-1}H-M_j=\eta_j
   \begin{pmatrix}z_j&-1\\-1&1/z_j\end{pmatrix},\qquad
 \eta_j\lesssim \Delta/v .
$$
故 $\operatorname{tr}(\gamma^{-1}H-M_j)R\lesssim D\Delta/v^2=:O(L)$。
取该列两槽归一左 Gram 为 $M,N$，$\operatorname{tr}M^s=\operatorname{tr}N^s=1$；如 R04 §1 作最优交叉酉变换，置
$$
 D_0=M\oplus N,\qquad X_0=D_0^{1/2}(R\otimes I)D_0^{1/2}.
$$
有 $\operatorname{tr}W X_0\ge1+\mu-O(L)$。由 [R03](R03-contact-modular-bridge.md) (3)–(4) 除以共同迹 $1+\mu$ 后还原，
$$
 \|X_0^{s/2}-\sqrt P\|_2^2+v^2\|M^{s/2}-N^{s/2}\|_2^2\lesssim L,
$$
这里用了 $(R^{s/2})_{12}=(\sqrt S)_{12}\asymp v$，无需固定非退化下限。再以 $R\otimes M$ 为基点按同文 (4) 展开，代价至多
$$
 C\big(R_{22}H_{22}+R_{12}H_{12}\big)\|M^{s/2}-N^{s/2}\|_2^2
 \lesssim (bD+v^2)L/v^2\lesssim_d L,
$$
因为 $H_{22}=v^2+u^2b\lesssim b$ 且 $v^2\ge d^2 b^t$。取 $Z=M^{s/2}$ 得 (1)。

**接口。** 在 $v\ge d b^{t/2}$ 全段，(1) 同时给 $b\|\sqrt P-\sqrt S\otimes Z\|_2^2\lesssim_d\Delta$ 和 $v^2 b^{-K}\|\sqrt P-\sqrt S\otimes Z\|_2^2\lesssim_d\Delta$。这只是两项余差预算；仍需另证相应带退化因子的模谱核比较，且 $v/b^{t/2}\to0$ 未包含。
