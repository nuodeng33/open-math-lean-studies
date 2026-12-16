# U64：半幂到三分幂的逐行桥及失衡分支

记 $\mathcal W_b(R)=\operatorname{tr}P R^b(I-P)R^{q-b}$。设 $A\succeq0$ 为任意有限两行分解上的矩阵，标量参考 $H$ 二阶正定且 $H_{12}\ne0$，$P$ 在两端各取对应行投影。假设
$$
 \operatorname{tr}A^q=\operatorname{tr}H^q,\qquad
 \operatorname{tr}P A^q=\operatorname{tr}P H^q,\qquad
 \mathcal W_{q/2}(A)\ge\mathcal W_{q/2}(H),\qquad q>0 .
$$
令 $\rho=\lambda_{\min}(H)/\lambda_{\max}(H)$。若两行在最大谱点上的标量权均不小于 $\rho^{q/2}/(1+\rho^{q/2})$，则
$$
 \mathcal W_{q/3}(A)\ge\mathcal W_{q/3}(H),                         \tag{1}
$$
且半幂的严格号传递为严格号。这里只有谱矩条件，无需指定维数或极值。经典证明，未作 Lean 验证。U63 的半幂比较可供调用；本稿仍缺小权分支，且未排除全部两列。

## 1. 三阶展开与同一半幂余量

同除以 $\lambda_{\max}(H)$ 后，记 $Y=A^{q/3},Y_0=H^{q/3}$。后者谱为 $1,t=\rho^{q/3}$。设较小谱权 $0<w\le1/2$ 在第一行，写 $u=w+(1-w)t,\ v=1+t-u$；$P$ 取第一行。两行各在 $Y$ 的行压缩谱基下写
$$
 Y=\begin{pmatrix}\operatorname{diag}(u_i)&K\\K^*&\operatorname{diag}(v_j)\end{pmatrix},
\quad R=\sum_{ij}u_i|K_{ij}|^2,\quad S=\sum_{ij}v_j|K_{ij}|^2,\quad W=R+S .
$$
$W=\mathcal W_{q/3}(A)$。令 $R_*,S_*,W_*$ 表示 $Y_0$ 端相应值，$\Delta R=R-R_*$ 等，$\Delta_{1/2}=\mathcal W_{q/2}(A)-\mathcal W_{q/2}(H)\ge0$。

设 $\nu_i$ 为每个第一行基向量的 $Y$ 谱分布，$\nu_*=w\delta_1+(1-w)\delta_t$，$m_j(\nu)=\int x^j\,d\nu(x)$。写 $M=\operatorname{tr}P Y^3=m_3(\nu_*)$，$D=m_2(\nu_*)=(1+t)u-t$。直接作分块乘法，
$$
 \sum_i m_3(\nu_i)=M,\quad
 \sum_i m_1(\nu_i)m_2(\nu_i)=M-W,\quad
 \sum_i m_1(\nu_i)^3=M-2R-S .                                    \tag{2}
$$
令 $U=m_{3/2}^2$，则
$$
 \sum_i U(\nu_i)\le\operatorname{tr}(P Y^{3/2}P)^2
 =M-\mathcal W_{q/2}(A)=U(\nu_*)-\Delta_{1/2}.                    \tag{3}
$$
只舍去了非对角平方和。对第二行同理，且 (3) 的余量是**同一个** $\Delta_{1/2}$。

## 2. 一个一般的行切不等式

若有任一关于概率权凸、关于谱变量三次齐次的势 $V$，满足
$\sum_i V(\nu_i)\le V(\nu_*)-\epsilon$，$\epsilon\ge0$，并且在 $\nu_*$ 的变分为 $f$（忽略加法常数），设
$$
 f(x)\ge H_0+H_1 x+H_2 x^2+H_3 x^3\quad(x\ge0)
$$
在 $1,t$ 两点取等且相切。只须对有限谱支撑取导，假设沿这两个正谱点的同比伸缩可用变分求导（本稿的矩势显然成立）。则
$$
 \lambda\,\Delta W-G(2\Delta R+\Delta S)\ge\epsilon,\qquad
 \lambda=\frac{H_2}u,\quad G=\frac{H_2D/u-H_1}{3u^2}.                \tag{4}
$$
事实上
$$
 E=V-\lambda m_1m_2+G m_1^3-H_3m_3
$$
的变分减去常数即为上述非负余式。沿同比伸缩求导，由双切得 $3E(\nu_*)=0$。对 $m_1=u$ 的分布，$E$ 关于概率权凸，故由线性下界得 $E\ge0$。其余非零情况按齐次性化回，零一次矩只可能为 $\delta_0$ 而各项均零。利用 (2) 对这些不等式求和并减去标量等式即得 (4)。

## 3. 取半幂势并消去行差

对 (3)，取 $V=U$，$f(x)=2m_{3/2}(\nu_*) x^{3/2}$。记 $a=\sqrt t$。对 $x=z^2$ 有恒等式
$$
 2(1+a)^3 z^3-
 [-a^3+3a(1+a+a^2)z^2+3(1+a+a^2)z^4-z^6]
 =(z-a)^2(z-1)^2[z^2+2(1+a)z+a].
$$
故可取 $\lambda_u=3m_{3/2}(\nu_*)(1+a+a^2)/(u(1+a)^3)>0$，$G/\lambda_u=b_u=(1+t-a-t/u)/(3u)$。对第二行交换 $u,v$。得到
$$
 \Delta W-b_u(2\Delta R+\Delta S)\ge\Delta_{1/2}/\lambda_u,
 \qquad
 \Delta W-b_v(\Delta R+2\Delta S)\ge\Delta_{1/2}/\lambda_v .         \tag{5}
$$
$b_u\ge0$ 等价于 $w\ge a^3/(1+a^3)$；$b_v$ 恒严格正。并有
$$
 3u^2v^2(b_u+b_v-3b_ub_v)
      =a(u-t)(1-u)(1+a+a^2)>0 .
$$
若 $b_u\ge0$，将两式分别乘以 $b_v,b_u$ 再相加，立得
$$
 (b_u+b_v-3b_ub_v)\Delta W\ge
   (b_v/\lambda_u+b_u/\lambda_v)\Delta_{1/2},
$$
包括一乘数为零的权端点。这证明 (1)。

## 4. 原上界问题中的精确适用范围

取 $4<q\le6,\ p=2q/(q-1)$，假定有严格全局最坏点，按 [U62 §1](U62-upper-eight-thirds-to-three.md) 开头的固定尺寸归约取 $A,H$，只用 $p>2$ 的紧化、$S\succ0,\ S_{12}>0$，不引用其中只对 $q<4$ 成立的核结论。任意行伸缩给 [U63](U63-cancelled-mass-half-power.md) 假设，一阶导数给两行质量。由 [U05](U05-cross-gap.md) 有 $\mathcal W_1(A)>\mathcal W_1(H)$，故 U63 等号不可能，即 $\Delta_{1/2}>0$。

* 在上述权域，(1) 严格。由 [L19](L19-two-channel-support.md) 的 $a=q/3$ 条件，排除三条独立标量外积的极值；对两列则得到 L19 的失配必要下界（不是两列排除）。
* 余下三条独立射线若存在，L19 强迫 $\Delta W<0$，故 $b_u<0$。由 (5) 第一式，必须
$$
 \Delta R\ge(1/b_u-1)\Delta W-\Delta_{1/2}/b_u>-\Delta W>0,
 \qquad \Delta S=\Delta W-\Delta R<2\Delta W<0 .
$$
这说明剩余问题同时涉及两侧方向，不应把 (5) 中的负权当作可直接相加的下界。
