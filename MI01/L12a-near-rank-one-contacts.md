# L12a：近秩一严格最坏点不能有两条不同的非负梯度射线

**定理。** 固定 $3/2\le p<2$、$\kappa>0$。在 [L05](L05-three-ray-lower-bound.md) 的未正则化下界极值中，固定两块行的有限输出维数上限，列数、列宽允许任意有限值，先删去零列。写 $C=C_p(T)$，按首奇异值为 $1$ 归一。设首左单位奇异向量 $h=(u,v)^t$ 两个分量都至少为 $\kappa$，次奇异值 $r$ 充分小（只依赖 $p,\kappa$）。若 $T$ 是一个**严格违例的全局最坏点**，则 $J_p(C)$ 的全部逐项非负列必在同一射线上。因 $J_p(C)=(CC^t)^{p/2-1}C$ 且严格最坏点的 $CC^t$ 可逆，原表对应列亦同斜率。

特别地，**两条异斜率正列加任意第三列**的严格最坏点不能沿此方式趋近秩一，第三列有多小、其方向有多远、是否含零槽或负梯度均不限。本定理不需要假设恰三列；不使用外部 Signed、Opposite 的结论，也不依赖 L10 的小偏角假设。它是关于全局极值的排除，**不能直接读成**该邻域内每个非极值输入的低指数比较。

核心是以一条靠近主谱线的实际正列作锚，导出其它接触形状的尖锐二次预算。若只用粗常数倍的二次预算，末节的迹消元无法闭合。以下为经典证明，未 Lean，未主张首创。

## 1. 统一极值记号和切平面

以下所有 $\lesssim$ 常数只依赖 $p,\kappa$。设
$$
 \alpha=(2-p)/p,\qquad q=p/(p-1)=2/(1-\alpha),\qquad
 s=q/2=1/(1-\alpha),\qquad t=1/\alpha,\qquad
 \mu=r^p,\quad \tau=\mu^\alpha,\quad \sigma=r^{p-1}.
$$
于是 $0<\alpha\le1/3,\ 1<s\le3/2,\ t\ge3,\ \mu^{1-\alpha}=\sigma^2,\ \sigma^2\tau=\mu$。记 $w=(v,-u)^t$，
$$
 S=(CC^t)^{p/2}=hh^t+\mu ww^t,\qquad
 \lambda=\frac{\|T\|_p^p}{\|C\|_p^p}<1,\quad
 \gamma=\lambda^{2/p},\qquad P=(TT^*)^{p/2}/\lambda,\qquad R=P^\alpha .
$$
由 [L01a](L01a-common-missing-space.md) §1，$0<r<1$ 且 $u,v>0$。沿用 [L11](L11-polar-coherence-window.md) §3 的行伸缩，$\operatorname{tr}P_{kk}=S_{kk}$。补零及作分块行酉变换使 $P_{12}\succeq0$；所有实际列和对偶形状同步变换。补零仅为书写，未在新增输出方向上假设最坏性。

令 $c_j=(\|T_{1j}\|_p,\|T_{2j}\|_p)^t$，$d_j=S^{-\alpha}c_j$，并写
$$
 X_j=h^t d_j=h^t c_j>0,\qquad d_j=X_j(h+e_jw),\qquad
 c_j=X_j(h+\tau e_j w).
$$
因为 $\sum d_jd_j^t=S^{1-\alpha}$，有
$$
             \sum X_j^2=1,\qquad\sum X_j^2 e_j^2=\sigma^2 .
$$
故有一实际列 $i$ 满足 $|e_i|\le\sigma$；充分小 $\sigma$ 下 $d_i$ 的两个分量严格正。这个锚列固定到底。

记每列的对偶形状为 $W_{kj}$，使 $\|W_{kj}\|_q\le1$，
$\operatorname{Re\,tr} W_{kj}^*T_{kj}=\|T_{kj}\|_p$，并且
$$
        J_p(T)_{kj}=\lambda\,d_{kj}W_{kj}.
$$
由 L05 §2 的 Euler 及单侧零槽证明即得：在非零原块取单位对偶支撑，零块允许收缩。特别在逐项非负梯度列中，原块都非零，因为 $S^\alpha$ 逐项严格正；两形状均为单位，零梯度系数也选单位支撑。定义
$$
 A_{kj}=W_{kj}W_{kj}^*,\qquad
 (M_j)_{kl}=\operatorname{Re\,tr}W_{kj}^* R_{kl} W_{lj}.
$$
由 L05 式 (3)（将其 $W,H$ 同时按首奇异值归一），对任意单列块阵 $U=(U_1;U_2)$ 有
$$
        \operatorname{tr}R UU^*\le\gamma^{-1}
            \binom{\|U_1\|_q}{\|U_2\|_q}^{\!t} S^\alpha
            \binom{\|U_1\|_q}{\|U_2\|_q}. \tag{1}
$$
确切地，原表在总支持内追加一列的右导给 $\operatorname{tr}R^\dagger FF^*\ge\gamma c(F)^t S^{-\alpha}c(F)$，再二次配方得 (1)。若补入输出零行，先将 $U$ 正交压回实际输出，左侧不变，右侧因压缩且 $S^\alpha\ge0$ 逐项而不增，故 (1) 仍成立。由 Euler 有 $R(d_{kj}W_{kj})_{k=1,2}=T_j/\gamma$，其中 $T_j$ 为原竖拼列。故 $M_j d_j=\gamma^{-1}S^\alpha d_j$；由 (1) 的纯行测试，$M_j$ 两个对角元均不超过 $\gamma^{-1}S^\alpha$ 对应值。实对称二阶差有核向量 $h+e_jw$，迹非负，故有 $\ell_j\ge0$ 使
$$
       M_j=\gamma^{-1}S^\alpha-\ell_j(w-e_jh)(w-e_jh)^t,
       \qquad \ell_j\le\tau/\gamma . \tag{2}
$$
末步取 $w$ 方向，利用 $M_j\succeq0$。

## 2. 一条近主方向的正列控制真实横向质量

置 $Z=\|P_{12}\|_1$、$Z_0=S_{12}$。有 $Z\le Z_0$。若有梯度列含非正项，L11 式 (6) 给严格小于；否则由 $P=J_p(T)T^*/\lambda$ 得
$Z\le\sum_j d_{1j}\|T_{2j}\|_p=Z_0$，用了迹范数 Hölder 和 $d_{1j}\ge0$。令
$$
 \delta=2uv(Z_0-Z)\ge0,\quad A=h^tPh,\quad B=w^tPw,\quad
 a=\operatorname{tr}A=1-\delta,\quad m=\operatorname{tr}B=\mu+\delta .
$$
在锚列上应用 [L12](L12-polar-stability.md)，其亏量为
$$
 0\le G=(1-\alpha)+\alpha a-h^t M_i h
          =\ell_i e_i^2-(\gamma^{-1}-1)-\alpha\delta. \tag{3}
$$
因此 $\ell_i>0$ 且
$$
 G+\gamma^{-1}-1+\alpha\delta\le\sigma^2\ell_i\le\mu/\gamma,\qquad
 1-\gamma\le\mu,\quad \delta\lesssim\sigma^2\ell_i,\quad
 a\asymp1,\quad m\asymp\mu,\quad 0\le m^\alpha-\tau\le\ell_i . \tag{4}
$$
最后一项由凹性 $m^\alpha-\tau\le\alpha\mu^{\alpha-1}\delta=\alpha\delta/\sigma^2$。

设 $H=A/a$，$Y=H^{1/q}$，并定义
$$
    A_* = a^\alpha-\operatorname{tr} H^{1-\alpha} h^t R h,\qquad
    B_* = m^\alpha-\operatorname{tr} H^{1-\alpha} w^t R w .
$$
对 $\xi=h,w$，相应 $\rho=a,m$，$L_\xi=A_*,B_*$，有
$$
 \begin{aligned}
 &L_\xi\ge0,\qquad
 \|\sqrt P(\xi\otimes I)-\xi\otimes(\sqrt{\rho}H^{1/2})\|_2^2
        \lesssim \rho^{1-\alpha}L_\xi,\\
 &\|R(\xi\otimes H^{(1-2\alpha)/2})-
            \xi\otimes(\rho^\alpha H^{1/2})\|_2^2
        \lesssim \rho^\alpha L_\xi .
 \end{aligned}\tag{5}
$$
第一行的 $\sqrt P(\xi\otimes I)$ 是两块竖拼阵。证明均按 $(P/\rho,H)$ 两谱基及 $\xi\otimes I$ 的重叠模平方求和：$\operatorname{tr}\xi^t P\xi/\rho=\operatorname{tr}H=1$，故 $\rho^{-\alpha}L_\xi$ 恰为 $(1-\alpha)x+\alpha y-x^{1-\alpha}y^\alpha$ 的加权和，$x$ 属于 $H$，$y$ 属于 $P/\rho$。应用 L12 §3 的两个标量比较即可。

由 (5)，$E=\operatorname{tr}(B-c_0 A)_+\lesssim m^{1-\alpha}B_*\lesssim\sigma^2 B_*$。事实上对该正部的支撑投影 $\Pi$，
$$
 \operatorname{tr}\Pi B\le2m\operatorname{tr}\Pi H+C m^{1-\alpha}B_*
      \le \frac{2m}{c_0 a}\operatorname{tr}\Pi B+C m^{1-\alpha}B_*,
$$
小 $r$ 时可吸收。在锚列上作 L12 得到的共同右酉变换，同步作用原列。由 L12 式 (1)、(5) 和本稿 (3)–(4)，
$$
 D_i:=\sum_{k=1,2}\left[
 b_Y(W_{ki})+\|A_{ki}^{s/2}-H^{1/2}\|_2^2\right],\qquad
                   D_i+A_*\lesssim\sigma^2(\ell_i+B_*). \tag{6}
$$
这里 L12 的未归一化首谱亏量等于 $a^{1-\alpha}A_*$；$F(W_{ki})=F(Y)=1$ 给 $b_{a^{1/q}Y}(W_{ki})\ge a^{1-1/q}b_Y(W_{ki})$，由标量 Young；平方根项把 $A^{1/2}$ 换成 $H^{1/2}$ 至多另加 $O(\delta^2)$。

下面闭合 $B_*$ 的界。以 $U_w=(w_k W_{ki})_{k=1,2}$、$U_{w0}=w\otimes Y$ 展开
$$
 w^t M_i w=\operatorname{tr}R U_w U_w^*
   =m^\alpha-B_*+O\big(D_i+\sqrt{m^\alpha B_*D_i}\big). \tag{7}
$$
证明：$R\preceq C(I_2\otimes H^\alpha)$ 由 L12 §1 的 $P\preceq D\lesssim I_2\otimes A$。因此二次项由 $b_Y$ 的左 Gram 切线控制。一次项先以 $m^\alpha(I_2\otimes H^\alpha)$ 代替 $R$，因
$q\operatorname{Re\,tr}Y^{q-1}(W_{ki}-Y)=-b_Y(W_{ki})$，所得为 $O(D_i)$。余下一次项用 (5) 第二行，$Y=H^{(1-2\alpha)/2}H^{\alpha/2}$，把 $H^{\alpha/2}$ 对应的右侧二次量用 $b_Y$ 的右 Gram 切线控制，即得 (7)。

(2) 给左侧恰为 $\tau/\gamma-\ell_i$。由 (4)、(6)，
$$
 B_*\le 2\ell_i+C(\sigma^2+\sigma\sqrt\tau)(\ell_i+B_*).
$$
吸收后得到
$$
       B_*\lesssim\ell_i,\qquad D_i+A_*\lesssim\sigma^2\ell_i . \tag{8}
$$
特别，所有误差均相对于可能极小的真实接触亏量 $\ell_i$，没有用正的统一违例幅度。

## 3. 真实对角块的相对误差

令
$$
 \widehat P=(a hh^t+m ww^t)\otimes H,\quad
 \widehat R=\widehat P^\alpha,\qquad
 c_k^\circ=a^\alpha h_k^2+m^\alpha w_k^2,\qquad
 K_k=R_{kk}-c_k^\circ A_{ki}^{s-1}.
$$
由 (5)、(8)，
$$
 \|\sqrt P-\sqrt{\widehat P}\|_2^2\lesssim\sigma^2\ell_i,\qquad
 \|(R-\widehat R)(I_2\otimes H^{(1-2\alpha)/2})\|_2^2\lesssim\tau\ell_i .
$$
这里 $\sigma^2\lesssim\tau$。我们要用的两种误差界为
$$
           \|K_k\|_t^t\lesssim\sigma^2\ell_i,\qquad
           \operatorname{tr}K_k^2 A_{ki}^{2-s}\lesssim\tau\ell_i .\tag{9}
$$
给出换权细节。对半正定 $X,Y'$，有
$$
 \|X^\alpha-(Y')^\alpha\|_t^t+
 \operatorname{tr}\big(X^\alpha-(Y')^\alpha\big)^2 (Y')^{1-2\alpha}
                   \lesssim\|\sqrt X-\sqrt{Y'}\|_2^2 .
$$
第二项是 L12 式 (6) 的标量比较。第一项用 Schatten $t$ 次幂函数从 $(Y')^\alpha$ 到 $X^\alpha$ 的一阶余差控制 $t$ 次增量（$t>2$ 的中点 Clarkson 证明见 [L10](L10-signed-projection.md) §1），而该余差由双谱基展开与右侧可比。先对 $P,\widehat P$ 应用第一项，取对角块不增 Schatten 范数；再对 $A_{ki}^s,H$ 应用两项，注意 $s\alpha=s-1$。结合 (8) 即得 (9) 首式及 $\operatorname{tr}K_k^2 H^{1-2\alpha}\lesssim\tau\ell_i$。

最后令 $N=A_{ki}^{s/2}-H^{1/2}$，有 $A_{ki}^s\preceq2H+2N^2$。由 $s(1-2\alpha)=2-s$、算子单调及 [L08](L08-triangular-stability.md) 式 (8) 的分数幂 Ky Fan 界，
$$
 \operatorname{tr}K_k^2 A_{ki}^{2-s}
   \lesssim \operatorname{tr}K_k^2 H^{1-2\alpha}
                      +\|K_k\|_t^2\|N\|_2^{2(1-2\alpha)}
   \lesssim\tau\ell_i+\sigma^2\ell_i .
$$
这里 Hölder 指数由 $2/t+(1-2\alpha)=1$ 给出，得到 (9)。

## 4. 另一条射线的尖锐预算

反设有逐项非负的 $d_j$ 满足 $e_j\ne e_i$。记
$$
 b_i'=h+e_iw,\qquad c_i'=h+\tau e_iw,\qquad
 \Delta=e_j-e_i,\qquad L_*=\ell_i+\ell_j>0 .
$$
由于 $d_j\ge0$，$-u/v\le e_j\le v/u$，故 $|\Delta|\lesssim1$，但不要求 $|\Delta|$ 离零。定义
$$
 f_k=1-\operatorname{tr}A_{ki}^{s-1} A_{kj}\ge0,\qquad
 \lambda_k=\gamma^{-1}(b_i')_k(c_i')_k .
$$
两列中每个形状都归一为单位范数，$\operatorname{tr}A_{ki}^s=\operatorname{tr}A_{kj}^s=1$。则有**常数恰为一**的预算
$$
               \sum_k\lambda_k f_k\le\ell_j\Delta^2 .\tag{10}
$$
证明：在 (1) 取 $U_k=(b_i')_k W_{ki}$，由 (2) 取等。向两块共同附加一条输入坐标 $\sqrt{\varepsilon} z_k$，在 $\varepsilon=0$ 取右导。因 $(b_i')_k>0$，第 $k$ 个 Schatten $q$ 范数右导数是
$\langle z_k,A_{ki}^{s-1}z_k\rangle/(2(b_i')_k)$，包括奇异边际（$s>1$）。故
$$
 R\preceq\gamma^{-1}\operatorname{diag}
  \left(\frac{(c_i')_1}{(b_i')_1}A_{1i}^{s-1},
        \frac{(c_i')_2}{(b_i')_2}A_{2i}^{s-1}\right).
$$
取测试列 $((b_i')_kW_{kj})_{k=1,2}$ 后左侧为
$(b_i')^t M_j b_i'=\gamma^{-1}(b_i')^t S^\alpha b_i'-\ell_j\Delta^2$，右侧为
$\sum_k\lambda_k(1-f_k)$。这就证明了 (10)。又 $\lambda_k\gtrsim1$ 且
$$
        c_k^\circ/\lambda_k=1+O(\sigma+\tau),
        \quad \|A_{ki}^{s/2}-A_{kj}^{s/2}\|_2^2\lesssim f_k\lesssim\ell_j\Delta^2 .
        \tag{11}
$$
首项用 (4) 和 $|e_i|\le\sigma$，第二项是双谱基比较。

比较同一行两个接触矩阵的对角元。由 (9)–(11)，对 $k=1,2$ 有
$$
 (M_i)_{kk}-(M_j)_{kk}=c_k^\circ f_k+\mathcal R_k,\qquad
              |\mathcal R_k|\le o(1)L_*|\Delta| . \tag{12}
$$
此处及以下 $o(1)$ 随 $r\to0$，一致于全部允许的接触差、维数和列数。展开左侧知余项为 $\operatorname{tr}K_k(A_{ki}-A_{kj})$。对正阵 $X,Y'$，双谱基上以 Cauchy–Schwarz 配权 $(x+y)^{s-2}$，得
$$
 |\operatorname{tr}K_k(X-Y')|\lesssim
  \|X^{s/2}-(Y')^{s/2}\|_2
        \big[\operatorname{tr}K_k^2 (X^{2-s}+(Y')^{2-s})\big]^{1/2}.
$$
这使用 $(x-y)^2(x+y)^{s-2}\asymp(x^{s/2}-y^{s/2})^2$。取 $X=A_{ki},Y'=A_{kj}$，如 (9) 末步将第二权 $(Y')^{2-s}$ 换到 $X^{2-s}$，增加的量至多为常数乘 $\|K_k\|_t^2 f_k^{1-2\alpha}$。所以
$$
 |\mathcal R_k|\lesssim
 \sqrt{\tau\ell_i\ell_j}\,|\Delta|
      +(\sigma^2\ell_i)^\alpha(\ell_j\Delta^2)^{1-\alpha}
 \lesssim(\sqrt\tau+\sigma^{2\alpha}) L_*|\Delta| .
$$
因为 $2(1-\alpha)>1$ 且 $|\Delta|$ 有上界，得到 (12)，不损失近重合射线的相对精度。

## 5. 消掉二次项

将 (12) 相加，由 (10)、(11)，
$$
 \begin{aligned}
 \ell_j(1+e_j^2)-\ell_i(1+e_i^2)
   &=\operatorname{tr}M_i-\operatorname{tr}M_j\\
   &\le [1+O(\sigma+\tau)]\ell_j\Delta^2+o(1)L_*|\Delta|.
 \end{aligned}
$$
左侧展开的 $\ell_j\Delta^2$ 精确消掉，$|e_i|\le\sigma$，故
$$
              \ell_j-\ell_i\le o(1)L_*|\Delta|,\qquad \ell_i\ge L_*/3
              \tag{13}
$$
对充分小 $r$ 成立。

若 $\Delta>0$ 取 $k=1$，则 $v-u e_i\ge\kappa/2$，且
$0\le v-u e_j=v-u e_i-u\Delta$。若 $\Delta<0$ 取 $k=2$，则
$u+v e_i\ge\kappa/2$，且 $0\le u+v e_j=u+v e_i-v|\Delta|$。两种情形都给
$$
               (w_k-e_j h_k)^2-(w_k-e_i h_k)^2\le-c|\Delta|
$$
其中 $c>0$ 只依赖 $\kappa$。由 (2)、(13)，该行
$$
 \begin{aligned}
 (M_i)_{kk}-(M_j)_{kk}
  &=\ell_j(w_k-e_j h_k)^2-\ell_i(w_k-e_i h_k)^2\\
  &\le o(1)L_*|\Delta|-c\ell_i|\Delta|
  \le -cL_*|\Delta|/4
 \end{aligned}
$$
当 $r$ 足够小。这与 (12) 中 $f_k\ge0$ 矛盾。定理得证。

**量词和缺口。** 若所有梯度列非负，本定理使它们同射线，违背 $r>0$。若存在负梯度列，本稿只证明余下非负梯度列同射线；如需将该情况整体排除，必须另行使用或证明相应的有符号比较，且不能把外部陈述误作本稿的独立证明。常数对固定 $\kappa,p$ 一致，但没有证明 $\kappa\downarrow0$、$p\uparrow2$ 的一致性。全程对比的是同一最坏表的实际接触，未将任意非极值表替换成仍位于同一谱邻域的极值。
