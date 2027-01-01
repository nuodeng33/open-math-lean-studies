# 一次射影丛推拉保持普通读数，把任意辅助维数送到同一条二次曲线

沿 129，令
$$
 Q=\{\textstyle\sum_{j=1}^r x_j y_j+w^2=t^2\},\quad
 D=\{t=0\}\subset Q,\qquad
 S=\{x_1 y_1+w^2=t^2\}=Q^2,\quad C=\{t=0\}\subset S.
$$
$Q$ 正平面取 $L=\{y_j=0,\ w=t\}$，$S$ 正直线取 $L'=\{y_1=0,\ w=t\}$。在 $S$ 上也可取 $j_p$，按两族差限到 $C$ 定向。这里 $C\simeq\mathbf P^1$，辅助反号线即 $H^1(C,\mathcal O_C(-1))$，其中 $\mathcal O_C(-1)=\mathcal O_{\mathbf P^1}(-2)$。用 $S=\mathbf P^1\times\mathbf P^1$、$C$ 为对角线可直接验证两族差限制后非零。

取参数化直线的射影丛
$$
          a:P=\mathbf P_S(\mathcal O_S(-1)\oplus\mathcal O^{r-1})
                \longrightarrow S.
$$
令 $f:P\to Q$ 把重数一的 tautological 向量放入 $(x_1,y_1,w,t)$，其余 $r-1$ 枚放入 $y_2,\ldots,y_r$，并令 $x_2=\cdots=x_r=0$。各纤维上是线性嵌入。记 $P_m=a^{-1}(mC)$，$f_m:P_m\to mD$ 与 $a_m:P_m\to mC$ 为诱导映射。下文惯例与 $B$ 直积。

**工作手证。** 对每份 $F\in\operatorname{Perf}(B\times mD)$、$m\ge2$、每个整数 $s$，
$$
       G_s=Ra_{m,*}\big(L f_m^* F\otimes\mathcal O_P(s)\big)
                                  \in\operatorname{Perf}(B\times mC),
              \qquad \boxed{j_p(G_s)=j_p(F)} .                      \tag{1}
$$
若 $F$ 集合论支撑在 $B\times\Lambda$，$\Lambda=\{y_j=w=t=0\}$，则 $G_s$ 支撑在 $B\times\{o\}$，$o=[1:0:0:0]\in C$。这是带支撑的降维，未假设 $F$ 的导出约化从该平面推来。

## 一　射影丛的各次矩

对 $T=L f_m^* F$，由 [Thomason–Trobaugh 定理 4.1](https://www.preschema.com/teaching/2020-ss/kdescent/refs/Thomason-Trobaugh%20-%20Higher%20algebraic%20K-theory%20of%20schemes.pdf#page=83)
$$
               [T]=\sum_{u=0}^{r-1} a_m^*[M_u]\,[\mathcal O_P(-u)] .
$$
射影丛的导出推前保完美，且 $[M_0]=[Ra_{m,*}T]$。令 $H=c_1(\mathcal O_P(1))$，$\eta'$ 为 $S$ 上的直线差。普通陈特征限到底层 $P_1$ 的环境微分，固定 $B$ 的 $(p,p)$ 分量并取反号。在辅助形式及上同调次数同为 $i$，$1\le i\le r$ 时得
$$
              a^*\eta'\,\frac{H^{i-1}}{(i-1)!}
                          \sum_{u=0}^{r-1}(-u)^{i-1} j_p(M_u).      \tag{2}
$$
因 $C$ 仅一维，辅助反号只发生在次数一，$H$ 取不变项。

各 $a^*\eta' H^{i-1}$ 都非零。只需乘到 $i=r$。将
$\Omega^r_P|_{P_1}$ 按相对微分过滤，投往垂直次数 $r-1$ 的商
$a^*(\Omega^1_S|_C)\otimes\omega_{P_1/C}$，再沿射影丛取迹。该乘积给回 $\eta'|_C$，因为相对超平面类的顶次幂积分为一。所说均指普通微分限系数，不用奇异底的上同调推前公式。

从原来的 $T$ 计算同一分量，$i<r$ 为零。事实上
$$
 H^i(D,\Omega_Q^i|_D)^-=H^i(D,\Omega_D^{i-1}(-1))=0,\qquad i<r
$$
由负扭 Kodaira–Akizuki–Nakano 消失，次数和 $2i-1<2r-1$。$i=r$ 时仅是 $f^*\eta\,j_p(F)$。于是 (2) 给出前 $r-1$ 个矩为零，末矩由 $j_p(F)$ 唯一决定。系数 Vandermonde 矩阵可逆。

## 二　标量和支撑都直接确定

用测试输入 $\mathcal O_L|_{mD}$ 校准系数，此处取导出限制。$f^{-1}L$ 与射影丛的无穷远面不交，恰为 $L'$。在 $x_1=1$ 上，$y_1$ 可解出，$f$ 拉回 $L$ 的局部正则方程为各 $y_j$（$j>1$）及 $w-t$，仍为正则列。故导出拉回没有额外项。再限到 $P_m$，$t^m$ 在 $L'$ 上仍正则，推前得到 $\mathcal O_{L'}|_{mC}$。这两份的 $j_0$ 同为 $1/2$。由 (2)，任一 $p$ 的各矩均为同一组标量乘法，故 $j_p(M_0)=j_p(F)$。又 $f^*\mathcal O_Q(1)=\mathcal O_P(1)$，辅助扭转不改变读数，由第一节的低次消失即可，所以 (1) 对所有 $s$ 成立。

同理 $f^{-1}\Lambda$ 仅为 $o$ 上第一坐标方向的一点。对任一集合论支撑在 $B\times\Lambda$ 的完美复形，其拉回及推前在 $o$ 外为零。特别将 129 的整类用局部化写为一份带支撑完美复形后，得到所有允许方向的**单点辅助支撑**表示。这里不宣称 $mC$ 上的普通读数能恢复原高维辅助截取的全部微分段。
