# 换成两个分支点后，可以在任意维控制所有自积

以下另造一族。取任意光滑复射影连通曲线 $C$，属 $n\ge2$，两点 $P\ne Q$。给出
$$
 B=C^{(n)},\quad D_P=P+C^{(n-1)},\quad D_Q=Q+C^{(n-1)},\quad
               W=P+Q+C^{(n-2)} .
$$
记 $J=\operatorname{Pic}^n C$，选平移后与 Jacobian 等同，$b:B\to J$ 为 Abel 映射。$\Theta_P=P+W_{n-1}$ 及 $\Theta_Q=Q+W_{n-1}$ 为两份不同的 theta 平移。取 $J$ 上**任一**平方根
$$
                   L^2\simeq \mathcal O_J(\Theta_P+\Theta_Q).
$$
给定两份 theta 除子确定二重覆盖。以下指定它的一张光滑射影模型 $Y$，允许任意 $C$，不要求 Brill–Noether 一般性。

## 1. 两个 theta 的共同例外项完全相消

在 $C\times B$ 取通用有效除子 $\mathcal U$，写 $\pi$ 为到 $B$ 的投影。对 $\mathcal O(\mathcal U)$ 用
$$
            0\to\mathcal O\to\mathcal O(\mathcal U)
                                \to\mathcal O_{\mathcal U}(\mathcal U)\to0 .
$$
末项的推前是秩 $n$ 丛，接到 $H^1(C,\mathcal O_C)\otimes\mathcal O_B$，后者也秩 $n$。记连接矩阵的行列式零除子为 $E$。一般有效 $n$ 点的完全线性系只有一个点，故此行列式一般不为零。

有精确 Cartier 等式
$$
                   b^*\Theta_P=D_P+E,\qquad b^*\Theta_Q=D_Q+E.       \tag{1}
$$
证明可直接用局部二项复形。$R\pi_*\mathcal O(\mathcal U)$ 可由 $\mathcal O_B\oplus M\to H^1(\mathcal O_C)\otimes\mathcal O_B$ 表示，其中第一列为规范截面，微分在该列为零，$M=\pi_*\mathcal O_{\mathcal U}(\mathcal U)$。这由上面的正合列在仿射开集上取锥得到。

对 $\mathcal O(\mathcal U-P)$，增加一行到 $\mathcal O(\mathcal U)|_{\{P\}\times B}$ 的评估，使矩阵成方阵。沿第一列展开，行列式恰为上面的连接行列式乘以规范截面在 $P$ 的值。后者的零除子为 $D_P$，在有重根处也可按局部首一多项式的常数项核验。方阵行列式的零除子就是 $b^*\Theta_P$，因为 $n-1$ 次线丛族的零 Euler 特征行列式给出 theta。在通用 Picard 簇上这个陈述也可由支撑为不可约 $W_{n-1}$，一般一点只有一个截面，核余核间的一阶映射对偶为两非零截面之积而非零，直接核对重数一。逐点选择的通用丛相差底丛不影响该行列式。对 $Q$ 同理，(1) 得证。

## 2. 先认出曲线上的根

置 $L_B=b^*L(-E)$。由 (1)，$L_B^2=\mathcal O_B(D_P+D_Q)$。取任一 $M_0^2\simeq\mathcal O_C(P+Q)$，在 $C^n$ 取其外积，用自然排列下降到 $B$，记为 $M_0^{(n)}$。对角线处的稳定子在一维纤维上只交换相同的一维因子，故下降成立。它的平方也是 $\mathcal O_B(D_P+D_Q)$。两者差二挠线丛，且 $b$ 是光滑射影簇之间的双有理映射，所以 $B$ 的二挠皆来自 $J$。例如可用双有理不变的基本群和 Kummer 正合列，再用 Abel 映射在一次整同调上的同构。故存在一份 $M^2\simeq\mathcal O_C(P+Q)$，使 $L_B=M^{(n)}$。改变 $L$ 对应于改变 $M$ 的二挠扭曲。

取 $R\to C$ 为这份根在 $P,Q$ 处分歧的二重覆盖。则 $Y_0\to B$ 为分支 $D_P+D_Q$、根 $M^{(n)}$ 的二重覆盖。它也是 $R^n$ 除以偶次换层及全部重排的商。确实在点互异且离开分支处，逐点选择提升再将各平方根相乘就给出相应覆盖，有限正规化唯一。$Y_0$ 正规，因为 $D_P,D_Q$ 横截，沿 $W$ 的模型为 $z^2=xy$。横截性在重复点处由 $P,Q$ 两个不同的局部参数盘给出。

## 3. 选定的光滑模型

取 $\widehat B=\operatorname{Bl}_W B$，在其上取由 $L_B$ 的拉回减去一次例外给出的二重覆盖 $Y$。两条严格变换无交，故 $Y$ 光滑射影，且支配 $Y_0$。在 $W$ 上方每个纤维是二重点极小解消的一条射影直线。由 (1)，这也给出原来 $J$ 上所给二重覆盖的光滑射影模型。
