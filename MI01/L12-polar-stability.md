# L12：部分迹极分解的定量稳定性

**引理。** 固定 $0<\alpha<1/2$，$q=2/(1-\alpha)$，$s=q/2$，$F(W)=\operatorname{tr}|W|^q$。令 $h=(u,v)^t,\ w=(v,-u)^t$ 为正交单位基，$u,v\ge\kappa>0$。两行已补到同一有限维，$P\succeq0$，在原行基中 $P_{12}=P_{21}\succeq0$。这是 [L11](L11-polar-coherence-window.md) 取最大相干值的极分解规范。定义
$$
 R=P^\alpha,\qquad A=h^t P h,\quad B=w^t P w,\qquad
 X=A^{1/q},\quad E=\operatorname{tr}(B-c_0A)_+,\quad c_0=\kappa^2/2 .
$$
标量行向量省略张量单位。对任意同阶复方阵 $W_1,W_2$，置
$$
 U=\binom{uW_1}{vW_2},\qquad
 G=\alpha\operatorname{tr}A+(1-\alpha)[u^2 F(W_1)+v^2 F(W_2)]-\operatorname{tr}R UU^*,
 \quad b_X(W)=F(W)-F(X)-q\operatorname{Re\,tr}X^{q-1}(W-X).
$$
则 $G\ge0$，且有一个**共同右酉变换** $V$ 使
$$
 \boxed{\quad
 \sum_{i=1}^2 b_X(W_i V)
   +\operatorname{tr}A-\operatorname{tr}A^{1-\alpha}(h^t R h)
                    \ \lesssim_{\alpha,\kappa}\ G+E .
 \quad}\tag{1}
$$
所有常数与尺寸、秩、条件数无关。$E$ 是横向质量里相对 $A$ 过大的那一部分；不能一般地把它删除。例如 $P_{12}=0$ 时，$G$ 不约束两块的相对右酉方向。此引理单独不声称解决任一全部指数的比较。经典证明，未 Lean，不主张首创。

## 1. 两个边际的亏量及关联的 resolvent 度量

在本稿中 $\lesssim,\asymp$ 仅允许依赖 $\alpha,\kappa$。记
$$
 D_1=P_{11}+(v/u)P_{12},\quad D_2=P_{22}+(u/v)P_{12},\quad
 D=\operatorname{diag}(D_1,D_2),\qquad L=P_{12}/(uv).
$$
则
$$
 D-P=ww^t\otimes L,\quad A=u^2D_1+v^2D_2,\quad B=v^2D_1+u^2D_2-L.
$$
特别 $0\preceq L\lesssim D_i$，且 $L\succeq c_0 A-E_0$，其中 $E_0=(B-c_0 A)_+$。最后一式因 $v^2D_1+u^2D_2\succeq2c_0 A$。写 $M_i=(W_iW_i^*)^s$，极分解 $W_i=M_i^{1/q} V_i$，奇异时补成酉阵。由 $D^\alpha\succeq R$ 及
$$
 \alpha\operatorname{tr}C+(1-\alpha)\operatorname{tr}M
                 -\operatorname{tr}C^\alpha M^{1-\alpha}
                \asymp \|C^{1/2}-M^{1/2}\|_2^2\quad(C,M\succeq0)
$$
得
$$
 G\asymp\sum_i\|D_i^{1/2}-M_i^{1/2}\|_2^2
                      +\operatorname{tr}U^*(D^\alpha-P^\alpha)U\ge0. \tag{2}
$$
此处 $\|\cdot\|_2$ 为 Hilbert–Schmidt 范数。上列标量比较以及后面同类比较均在两个谱基下按重叠模平方求和，归一到 $x+y=1$ 后使用非负连续函数的唯一零点在 $x=y$、在那里二阶消失且二阶系数正。

对 $\lambda>0$，$\Delta=D-P\succeq0$，
$$
 (P+\lambda I)^{-1}-(D+\lambda I)^{-1}
 \succeq (D+\lambda I)^{-1}\Delta(D+\lambda I)^{-1}.
$$
用 $(I-H)^{-1}\succeq I+H$ 即得。代入分数幂差的积分表示，将 $uv$ 常数吸收，(2) 给
$$
 \int_0^\infty \lambda^\alpha\big\|L^{1/2}
 \big[(D_1+\lambda I)^{-1}W_1-(D_2+\lambda I)^{-1}W_2\big]\big\|_2^2d\lambda
 \lesssim G .
$$
可把 $W_i$ 换为 $D_i^{1/q}V_i$，因为 $L\lesssim D_i$，每一项的改变量平方积分不超过常数乘
$$
 \operatorname{tr}D_i^\alpha(M_i^{1/q}-D_i^{1/q})^2
                    \lesssim\|M_i^{1/2}-D_i^{1/2}\|_2^2 .
$$
最后一步也只需逐谱对的标量比较（允许左边在 $D_i$ 零谱额外消失）。记
$$
 f_\lambda(x)=\frac{x^{1/q}}{x+\lambda},\qquad
 K_\lambda=f_\lambda(D_1)V_1-f_\lambda(D_2)V_2 .
$$
换元得 $\int_0^\infty\lambda^\alpha f_\lambda(x)^2d\lambda=C_\alpha$ 对 $x>0$ 与 $x$ 无关，因 $2/q=1-\alpha$；在 $0$ 处为零。故
$\int\lambda^\alpha\operatorname{tr}E_0 K_\lambda K_\lambda^*d\lambda\lesssim\operatorname{tr}E_0=E$。用 $L+E_0\succeq c_0A$，得
$$
           \int_0^\infty\lambda^\alpha\operatorname{tr}
                       A K_\lambda K_\lambda^*d\lambda \lesssim G+E .\tag{3}
$$

## 2. 从 resolvent 的相关系数恢复两行基

对 $x,y>0$，上述两个标量函数在 $L_2(\lambda^\alpha d\lambda)$ 中的归一化相关为
$$
 \chi(x,y)=\frac{(xy)^{1/q}(x^\alpha-y^\alpha)}{\alpha(x-y)}
   =\frac{\sinh(\alpha t)}{\alpha\sinh t},\qquad t=\tfrac12\log(x/y).
$$
由分数幂差商积分式得第一等式，相等处取极限一。因 $0<\alpha<1$，$t\ne0$ 时 $0<\chi<1$，且
$$
             1-\chi^2\asymp1-\chi\asymp
                          \frac{(\sqrt x-\sqrt y)^2}{x+y}.
$$
这由 $t=0$ 处二阶、两端极限及紧性得出。在 $D_1,D_2$ 各自的谱基 $e_i,f_j$ 中，记谱值为 $x_i,y_j$，$c_{ij}=\langle e_i,f_j\rangle$。用 $D_1\lesssim A$ 及 $K_\lambda V_2^*$，(3) 控制
$$
 \sum_{ij} x_i\int_0^\infty\lambda^\alpha
 |f_\lambda(x_i)\langle e_i,V_1V_2^* f_j\rangle-f_\lambda(y_j)c_{ij}|^2\,d\lambda .
$$
正正谱对中，把第一项的复系数任意优化，积分下界为 $C_\alpha(1-\chi^2)|c_{ij}|^2$。交换两行再用 $D_2\lesssim A$ 可把权换成 $y_j$。故正正谱对的 $(\sqrt{x_i}-\sqrt{y_j})^2 |c_{ij}|^2$ 之和 $\lesssim G+E$。对 $y_j=0$，因 $L\lesssim D_2$，在这些向量上 $c_0 A\preceq L+E_0$ 给
$\sum_{i,j:y_j=0}x_i|c_{ij}|^2\lesssim E$；$x_i=0$ 同理。因此
$$
                     \|D_1^{1/2}-D_2^{1/2}\|_2^2\lesssim G+E .\tag{4}
$$

又由同一相关公式（单零时积分直接算），
$$
 \int_0^\infty\lambda^\alpha\operatorname{tr}D_i
                  (f_\lambda(D_1)-f_\lambda(D_2))^2 d\lambda
       \lesssim \|D_1^{1/2}-D_2^{1/2}\|_2^2 .
$$
故在 (3) 把 $K_\lambda$ 换成 $f_\lambda(D_i)(V_1-V_2)$，左侧 $A$ 同时换成 $D_i$，仍为 $O(G+E)$。积分给出
$$
         \operatorname{tr} A(V_1-V_2)(V_1-V_2)^*\lesssim G+E,\qquad
         \sum_i\|M_i^{1/2}-A^{1/2}\|_2^2\lesssim G+E .\tag{5}
$$
后一式用 (2)、(4) 及 $A^{1/2}\succeq u^2D_1^{1/2}+v^2D_2^{1/2}$ 的算子凹性，在 Hilbert–Schmidt 距离平方展开即可。

取 $V=V_1^*$。先由双谱基比较得
$$
 b_X(M_i^{1/q})+\operatorname{tr}X^{q-2}(M_i^{1/q}-X)^2
 \lesssim\|M_i^{1/2}-A^{1/2}\|_2^2.
$$
再置 $N=V_iV_1^*$，$\operatorname{Re\,tr}A(I-N)=\tfrac12\operatorname{tr}A(I-N)(I-N)^*$。对误差
$\operatorname{Re\,tr}X^{q-1}(M_i^{1/q}-X)(I-N)$，Cauchy–Schwarz 用权 $X^{q-2}$ 和 $X^q=A$；$(I-N)^*(I-N)=(I-N)(I-N)^*$。因 $F(M_i^{1/q}N)=F(M_i^{1/q})$，(5) 即给 $\sum b_X(W_iV)\lesssim G+E$。

## 3. 恢复首谱线的分数幂 Jensen 亏量

令 $a=\operatorname{tr}A-\operatorname{tr}A^{1-\alpha} h^t R h\ge0$（压缩凹性），$U_0=h\otimes X$，$H=UV-U_0$。记
$$
 a=\sum_{j,k} \big[(1-\alpha)x_j+\alpha p_k-x_j^{1-\alpha}p_k^\alpha\big]\,
               |\langle h\otimes e'_j,f'_k\rangle|^2 ,
$$
其中 $A$ 的谱对为 $(x_j,e'_j)$，$P$ 的为 $(p_k,f'_k)$；该式用 $h^t P h=A$。因 $2\alpha<1$，标量比较
$$
 x^{1-2\alpha}(p^\alpha-x^\alpha)^2
       \lesssim (1-\alpha)x+\alpha p-x^{1-\alpha}p^\alpha
$$
给出（记 $\mathcal A=I_2\otimes A^\alpha$）
$$
 \|(R-\mathcal A)(h\otimes A^{(1-2\alpha)/2})\|_2^2\lesssim a.
 \tag{6}
$$
由正阵 Gram 切线 $b_X(W)\ge s\operatorname{tr}X^{q-2}(W-X)(W-X)^*$，故 $\operatorname{tr}\mathcal A HH^*\lesssim G+E$。又 $R\preceq D^\alpha\lesssim\mathcal A$。将 $G$ 在 $U_0$ 展开（右酉不改变 $G$），基点值为 $a$，一次项为 $2\operatorname{Re\,tr}H^*(\mathcal A-R)U_0$，余项为
$(1-\alpha)\sum_i h_i^2 b_X(W_i V)-\operatorname{tr}R HH^*$。一次项的绝对值由 (6) 至多为 $C\sqrt{a(G+E)}$，因为
$X=A^{(1-2\alpha)/2}A^{\alpha/2}$，在迹中将 $A^{\alpha/2}$ 移到 $H$ 右侧，故此处精确用的是
**输入侧**二次量 $\operatorname{tr}A^\alpha H^*H\lesssim G+E$，这来自同一个 Gram 切线的伴随版本。于是
$a\le G+C(G+E)+C\sqrt{a(G+E)}$，吸收得 $a\lesssim G+E$，证毕。

**边界。** 本引理只在 $P$ 的行交叉块已半正定时给出共同右基；与实际矩阵配对时须同步作两行的极分解变换。没有将两个正号的块对偶支撑先验设为相同；正是 (3)–(5) 对它们的相对右酉差给出控制。
