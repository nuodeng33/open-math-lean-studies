# U55：穿过四次的相对伸缩余项，包括删行端点的双边控制

**结论。** 固定 $\delta>0$ 和 $L>1$。在 [U48](U48-cubic-scaling.md) 的上界严格全局极大值设置下，设
$$
 7/2\le q=p/(p-2)\le9/2,\quad s=p/2,\quad
 \operatorname{tr}S^s=1,\quad\lambda_{\min}(S),S_{12}\ge\delta .
$$
记 $Q=TT^*,\ A=(Q/\gamma)^{s-1},\ H=S^{s-1},\ \Delta=\mathcal C(A)-\mathcal C(H)>0$，
$\Gamma_R(x)=\operatorname{tr}(R^{1/2}(I+(x-1)P)R^{1/2})^q$，$P$ 为第一行投影。令
$$
 G=\Gamma_H-\Gamma_A,\quad
 a=G''(1)/2,\quad d=H_{11}^q-\operatorname{tr}A_{11}^q,\quad
 e=H_{22}^q-\operatorname{tr}A_{22}^q.
$$
则一致于 $0\le x\le L$，
$$
 G(x)=(x-1)^2\{a x+(x-1)(d x-e)\}+O_{\delta,L}(|q-4|\Delta).         \tag{1}
$$
不需三射线或零失配，也不需 $\Delta\to0$、固定矩阵尺寸或正谱下限。特别地，使用删掉一行处的余项时有**双边**界，不是把 U48 的单侧结论反向使用。经典证明，非 Lean。

## 1. 四次余式

记 $Y=A^{q/2},\ T_0=H^{q/2}$。由 [R03](R03-contact-modular-bridge.md) §§1–4，在两行酉换基、补零后有
$$
 Y_*=T_0\otimes Z_0,\qquad Z_0\succeq0,\quad \operatorname{tr}Z_0^2=1,\quad
 E=Y-Y_*,\qquad
 \|E\|_2^2=O(\Delta),\quad N_{ij}=\operatorname{Re}\operatorname{tr}Z_0 E_{ij}=O(\Delta).
 \tag{2}
$$
下标 2 为 Hilbert–Schmidt 范数。这里 $5/2\le p<3$；(2) 只用接触、质量与交叉量，不用 $\mathcal D_q$ 的方向。相关核在此指数紧集满足 R03 (6) 的一致上界，故 $a=O(\Delta)$。由 [U05](U05-cross-gap.md) (2)，$1-\gamma^{-q}=O(\Delta)$。另以 $v=S_{22},\ l=H_{22},\ Z=A/\gamma$，由行质量、Hölder 和 $\|Q_{22}\|_s\le v$，
$$
 0\le l^q-\operatorname{tr}Z_{22}^q
 \le l^q-(l-\Delta/v)^q\le ql^{q-1}\Delta/v
$$
（$\operatorname{tr}Z_{22}Q_{22}=lv-\Delta\ge0$）。换行同理，故 $d,e=O(\Delta)$。

取 $-1\le z\le L$，定义
$$
 r_z(t)=zt-(zt)^2/2+(zt)^3/3-(zt)^4/4-\log(1+zt),
 \qquad K_R(u)=P R(R+uI)^{-1}P\big|_{\operatorname{ran}P}.
$$
$\Gamma_R(1+z)$ 减去 $z=0$ 的四次 Taylor 多项式恰为
$$
 c_q \int_0^\infty u^{q-1}\operatorname{tr}r_z(K_R(u))\,du,\qquad
 |c_q|\lesssim |q-4|.                                               \tag{3}
$$
$q=4$ 时直接用多项式。$q<4$ 时先如 U48 (4) 用 $r_1(t)+t^4/4$ 的幂积分表示，$q>4$ 用 $r_1(t)$ 本身；常数分别由标量 $1$ 定出，前者正后者负，在 $q\to4$ 时分别由无穷端及零端的 $t^4/4$ 量级得到上述界。行列式引理后扣掉四次项，得到同一 $r_z$。严格地，未扣的多项式部分可在五个固定 $z$ 点插值后积分；(3) 在零附近是 $O_R(z^5)$，$z=-1$ 时零端至多多出对数，尾端为 $O_R(u^{-5})$（均不含外权）。

以下证明将 $R=A,H$ 的两个积分相减得到 $O_{\delta,L}(\Delta)$。用 $Y_*^{2/q}$ 代替 $H$ 不改积分：对 $Z_0$ 各谱线的正谱值 $\lambda$ 作 $u=\lambda^{2/q}v$，权恰为 $\lambda^2$，零线贡献零。

## 2. 压缩 resolvent 的带权二阶差

固定 $u>0$，记 $\beta=2/q,\ f(v)=v^\beta/(v^\beta+u)$，
$$
 W=f(Y),\quad W_*=f(Y_*),\quad R=W-W_*,\quad
 K=PWP,\quad K_*=PW_*P,\quad D=K-K_* .
$$
压缩均视为在 $\operatorname{ran}P$ 上，必要时以零延拓。定义
$$
 \mathcal B=
 \|(I-W)^{-1/2} W^{3/2} R (I-W_*)^{-1/2}\|_2^2
 +\|(I-W)^{-1/2} R W_*^{3/2}(I-W_*)^{-1/2}\|_2^2.
$$
则
$$
 \int_0^\infty u^{q-1}\mathcal B\,du\lesssim \|E\|_2^2 .              \tag{4}
$$
确实在 $Y,Y_*$ 两谱基中，只需将
$$
 (f(v)-f(w))^2\frac{f(v)^3+f(w)^3}{(1-f(v))(1-f(w))}
$$
积分（带同一外权）并控制为 $C(v-w)^2$。齐次令 $\max(v,w)=1$，另一个不超过 $1/2$ 时直接估计，否则用 $|f'|\lesssim f(1)$。所得上界为 $C(v-w)^2 f(1)^5(1+1/u)^2$，在给定 $q$ 窗口两端可积且一致。

关键的压缩界为
$$
 \left|\operatorname{tr}\big[r_z(K)-r_z(K_*)-r_z'(K_*)D\big]\right|
                  \lesssim \mathcal B.                              \tag{5}
$$
对 $0\le s,t<1$，由 $|r_z''(v)|\lesssim v^3/(1-v)^2$ 积分得标量余项至多
$C(s-t)^2(s^3+t^3)/((1-s)(1-t))$。故在 $K,K_*$ 的左右谱基中，只需控制
$$
 \sum_{ij}|D_{ij}|^2\frac{s_i^3+t_j^3}{(1-s_i)(1-t_j)}.               \tag{6}
$$

先证无分母部分 $\operatorname{tr}D^2(K^3+K_*^3)\lesssim\mathcal B$。参考 $Z_0$ 每条谱线上 $W_*$ 两个谱值一致可比，同为零时略去。因此 $\|D K_*^{3/2}\|_2\lesssim\|R W_*^{3/2}\|_2$（在每条线上把 $P K_*^{3/2}$ 左侧提出 $W_*^{3/2}$，剩余因子一致有界）。另有
$$
 \operatorname{tr}|D|^5\le\operatorname{tr}|R|^5
 \le\operatorname{tr}R^2(W^3+W_*^3)\le\mathcal B .
$$
中间一步在 $R$ 谱基用 $|R_{ii}|^3\le W_{ii}^3+(W_*)_{ii}^3\le(W^3+W_*^3)_{ii}$。把 $K^3=(K_*+D)^3$ 展开，混合项由 $\operatorname{tr}|D|^3 K_*^2$ 及 $\operatorname{tr}|D|^4 K_*$ 控制：其中 $\operatorname{tr}D^2 K_* D K_*$ 在 $D$ 谱基中用 $|d_i|^2 |d_j|\le(2|d_i|^3+|d_j|^3)/3$。二者再由双谱基标量 Young 控制为 $\operatorname{tr}D^2 K_*^3+\operatorname{tr}|D|^5$ 的常数倍。这处理 (6) 的两谱值均 $\le1/2$ 的项。

## 3. 在 $z=-1$ 也控制两个分母

记 $L_*$ 为整条参考谱线的投影之和：在线上 $W_*$ 最大谱值 $\ge1/8$ 就保留。它与 $P,W_*,K_*$ 交换，且 $W_*|_{L_*}\gtrsim I,\ W_*|_{L_*^\perp}\le I/8$。因
$$
 \|(I-K)^{-1/2}P(I-W)^{1/2}\|_{\rm op}\le1
$$
（乘伴随即得），参考端同理，故 (6) 中参考谱向量落于 $L_*$ 的部分至多
$2\|(I-W)^{-1/2} R L_*(I-W_*)^{-1/2}\|_2^2\lesssim\mathcal B$。这里和下文把 $K_*$ 的谱基选为同时对角化 $L_*$ 的谱基。

余下只须处理 $s_i\ge1/2$、参考向量落于 $L_*^\perp$ 的项。令
$$
 U=\mathbf 1_{[1/2,1)}(K)(I-K)^{-1/2}P,\qquad J=\mathbf 1_{[1/4,1)}(W),\quad L'=I-L_* .
$$
因 $|D_{ij}|=|s_i-t_j|\,|\langle i,j\rangle|$ 且 $t_j\le1/8$，所需上界归结为 $\|U L'\|_2^2\lesssim\mathcal B$。先记
$$
 \|U(I-W)^{1/2}\|_{\rm op}\le1,\qquad
 \|U J^\perp\|_{\rm op}\le 2,\qquad
 \|(I-W)^{-1/2}J L'\|_2+\|L_* R\|_2\lesssim\sqrt{\mathcal B}.
 \tag{7}
$$
末式第一项在 $W,W_*$ 双谱基中，对所选谱对 $W$ 值至少 $1/4$，相差至少 $1/8$，故可由 $\mathcal B$ 第一项控制；第二项由 $R$ 自伴和 $\mathcal B$ 第二项控制。

现用 $K U L'=U W L' P$（因 $[P,L']=0$）。右端略去末尾收缩 $P$ 前，展开
$$
 U W L'= U J W L'+ U J^\perp L_* W L'+ U J^\perp L' W L'.
$$
前两项由 (7) 和 $L_* W L'=L_* R L'$ 控制为 $O(\sqrt{\mathcal B})$。最后一项把 $W=JW+J^\perp W$ 代入，$JW$ 部分由 $\|J W L'\|_2\le\|J L'\|_2$ 仍有同样界。余下
$$
 U J^\perp L' J^\perp W L'=(U L'-U J L') J^\perp W L'
$$
至多 $\frac14\|U L'\|_2+O(\sqrt{\mathcal B})$。由于 $\|K U L'\|_2\ge\tfrac12\|U L'\|_2$，吸收即得所需。这证明了 (6)、(5)，没有假定单个 $I-K$ 在 $u\downarrow0$ 时有统一逆界。

## 4. 切项及四次系数还原

按 U48 §4，在 $Z_0$ 的每条正谱线 $\lambda$ 上，取 $T_0$ 的实谱基 $i,j$。$Y_*$ 的两谱值 $v_i=\lambda t_i$，$t_i$ 在正紧集。当前 $|r_z'(K_*)|\lesssim f(\lambda)^4(1+\lambda^\beta/u)$。用
$$
 (W-W_*)_{ij}= f[v_i,v_j] E_{ij}
 + \sum_k\langle i,e_k\rangle\langle e_k,j\rangle
       (y_k-v_i)(y_k-v_j) f[v_i,v_j,y_k]
$$
（$e_k,y_k$ 为 $Y$ 的谱基及谱值）。U48 同一插值估计给
$|f[v_i,v_j,y_k]|\lesssim f(\lambda)/\lambda^2$：正紧段用二阶导，远处用 $f(y)\le\max(1,(y/\lambda)^\beta)f(\lambda)$。因此二阶项的积分由
$$
 \int_0^\infty u^{q-1} f(\lambda)^5(1+\lambda^\beta/u)\,du\lesssim\lambda^2
$$
及 Cauchy 按谱线求和控制为 $O(\|E\|_2^2)$。一次项作 $u=\lambda^\beta v$，各线所得相同的有界线性系数乘 $\lambda E_{ij}$，总实部按 (2) 只依赖 $N$，故为 $O(\Delta)$。零线的切项为零。这与 (4)–(5) 证明 (3) 的两个积分之差为 $O(\Delta)$。

最后令 $\epsilon=|q-4|$。$G(1)=G'(1)=0$，记 $b,c$ 为三、四次 Taylor 系数，则
$$
 G(1+z)=az^2+bz^3+cz^4+O(\epsilon\Delta),\quad -1\le z\le L.
$$
交换两行的差为 $(1+z)^q G(1/(1+z))$（$z>-1$），故其三、四次系数是
$(q-2)a-b,\ c-(q-3)b+(q-2)(q-3)a/2$。两种次序分别于 $z=-1$ 给
$$
 e=a-b+c+O(\epsilon\Delta),\qquad
 d=(q-3)(q-4)a/2+(4-q)b+c+O(\epsilon\Delta).
$$
由于 $q-3\ge1/2$ 且 $a,d,e=O(\Delta)$，先得 $b,c=O(\Delta)$，再得 $c=d+O(\epsilon\Delta)$ 及 $b=a+d-e+O(\epsilon\Delta)$。代回即为 (1)。
