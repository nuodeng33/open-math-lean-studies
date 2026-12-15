# U62：两块行上界 $8/3\le p\le3$

**定理。** 对任意有限正行尺寸、任意有限块列数、各列任意相容有限宽度的复矩形块表 $T$，设 $C_p(T)_{ij}=\|T_{ij}\|_p$ 为 Schatten 范数压缩表，则
$$
              \boxed{\ \|T\|_p\le\|C_p(T)\|_p,\qquad 8/3\le p\le3.\ }
$$
实表视为复表即得。经典证明及[整数有理证书](check_U62.py)，非 Lean。这里只称此闭段，不声称 $2<p<8/3$ 或 MI-01 全题。独立端点为 [U57](U57-paired-Schur-potentials.md) 的 $8/3$ 和 [U49](U49-upper-near-three.md) 的 $3$；也可对任意固定矩阵从开段取连续极限。

## 1. 严格极值归约及参数

以下 $8/3<p<3,\ q=p/(p-2)=3+e,\ 0<e<1,\ K=q-1$。若有违例，按 [U61](U61-large-row-mismatch.md) §4 先补零至相同两行上限 $N,N$，保持任意列数与列宽，取 [G04](G04-global-extremal-pencils.md) 的全局严格最大比值 $\gamma=\|TT^*\|_{p/2}/\|VV^T\|_{p/2}>1$，$V=C_p(T)$，选独立标量列外积。$S=VV^T\succ0,\ S_{12}>0$，否则三角不等式已排除。归一 $\|S\|_{p/2}=1$，取 $H=S^{1/K}, A=(TT^*/\gamma)^{1/K}$；再同除 $H,A$ 以原 $H$ 最大谱值，$V,T$ 同除以该尺度的 $K/2$ 次方。此后 $H$ 谱为 $1,t$，$0<t<1$。

[R10](R10-continuous-upper-wy.md) 的假设由任意真实行伸缩的全局性直接给出，故 $\mathcal W(A)\ge\mathcal W(H)$。由 [U51](U51-wigner-yanase-support.md) 与 $\Delta=\mathcal C(A)-\mathcal C(H)>0$（[U05](U05-cross-gap.md)），三列不可能。一列违反 $S\succ0$，两列有零格由 [L08 §1](L08-triangular-stability.md) 的三角上界排除。故两列逐格正。由 U03 压成各块均 $n\times n,\ n\le N$，共轭转置仍为同环境全局最大，**两侧**均能应用 U07 的失配修正、U51、U60 和 U61。这里的 $t$ 是 $H$ 的谱比，不是 R10 的辅助变量。

沿用 U61 的正行列式角分解
$$
 V=O_\theta\operatorname{diag}(1,b)O_\phi^T,\qquad
 s=\sqrt t,\quad a=s^e,\quad b=t^{K/2}=s^2 a,\quad r=b^2,\quad d=\frac{1-t^q}{1-t}.
$$
这里 $s$ 仅为谱参数。由 U61 (8)，必要时同时翻转两行两列，且可转置，故
$$
 \theta\ge\phi>\pi/4,\quad 0<\omega=\cos^2\theta\le\omega'=\cos^2\phi<1/2,\quad
 z=b\frac{\tan\phi}{\tan\theta}\in(r,b] .
$$
记 $\tau$ 为 U51 的相切系数 $c_{\rm U51}/2$。由 U51 (3) 及 U61 已定的符号，$m_L\ge\sqrt\tau$，不只用它较弱的统一下界。令 $\delta=\sqrt\tau(1-r)$，则 U61 (2) 给
$$
 \delta\le d(1-2\omega')-q\frac r z\frac{(1-2\omega)(1-\omega')}{1-\omega}
 \le(d-qb)(1-2\omega').                                               \tag{1}
$$
右式用 $b\sin(2\phi)/\sin(2\theta)\ge b$。因而 $d-qb>\delta$，且
$$
 \omega'\le w_*:=\frac{d-qb-\delta}{2(d-qb)},\qquad
 \frac r z\le\frac{d-\delta}{q(1-2w_*)},\qquad
 \frac{\omega}{1-\omega}=\frac{z^2}{r}\frac{\omega'}{1-\omega'} .        \tag{2}
$$
第二式用 $(1-\omega)/(1-2\omega)$ 递增。

## 2. 曲率的谱依赖与两变量证书的目标

置 $\varepsilon=e(1-e)(e+13)/(60(1+e))$，由 [U60](U60-large-row-finite-stretch.md) §4，$1-\tau\le\varepsilon<1/24$。先排 $s\ge1/2$。因
$$
 \frac{d-q b}{1-r}=\frac1{1-t}-\frac{(K+1)b-b^2}{1-b^2},
$$
右侧随 $K$ 增：末分式导数为
$b[1+(\log s)(q(1+r)-2b)/(1-r)]/(1-r)\le0$，用 $q-2b/(1+r)\ge K$ 及 $-K\log s\ge\tanh(-K\log s)=(1-r)/(1+r)$。取 $K=3$，有 $19(1-s^6)-20(1+s^2+s^4+s^6-4s^3)>0$：以 $s=(1+2X)/(2+2X)$ 代入并乘 $(2+2X)^6$，升幂系数为 $137,1548,6220,11680,10480,3648$。故比值小于 $19/20<\sqrt\tau$，矛盾。

在 $0<s\le2/7$ 还可用
$$
 \frac{1-\tau}{s}\le
 \mu=\min\left\{\frac{\varepsilon}{s},\
 \frac{q(1+s b)\,[a e-s(1-a^2)/(1-s^2)]}
      {2(1-s b)(1-s a)(1-Ks a)}\right\}.                              \tag{3}
$$
确实，U51 的曲线量写成
$$
 T_0=\frac{t(1-sa)^2}{(1-sb)^2},\qquad
 F_0=\frac{2s b}{(1-s b)^2}\left[e-\frac{s(1-a^2)}{a(1-s^2)}\right].
$$
方括号是 $e-\sinh(e v)/\sinh v$，$v=-\log s$，正且随 $t$ 减（$x\coth x$ 递增）。因此
$tF_0'/F_0\le q(1+sb)/(2(1-sb))$，$tT_0'/T_0\ge(1-Ksa)/(1-sa)>0$，导数对 $t$ 取。代 $1-\tau=F_0'/(2T_0')$ 得 (3)。

为便于逐项独立核验，先列明 §6 证书仅用到的标量结论。在 $0<e<1$ 及 (1) 下，必有
$$
                        0<s<2/7 .                                    \tag{4}
$$
在该范围，任取 $s\le M\le2$ 满足
$M^K(1-b)^5/(1+Ms+M^2s^2)\le1$，则
$$
 \mu M+2e a\left(1-\frac{M^K(1-b)^5}{1+Ms+M^2s^2}\right)
         +2(1+t)s(M-s)<3/4 .                                        \tag{5}
$$
另外令
$$
 H_0=(1-3t)\left(1-t-\frac{27(d-\delta)}{q(1-2w_*)}\right).
$$
则
$$
 H_0>0,\qquad
 4w_*\max\left\{\frac1{H_0},\frac{27}{2+H_0}\right\}
       < (1-w_*)^2(1-t)H_0 .                                        \tag{6}
$$

## 3. 小行切势的精确系数及符号

取第一行投影，$H=\left(\begin{smallmatrix}h&g\\g&l\end{smallmatrix}\right)$，$h=t+(1-t)\omega,\ l=1-(1-t)\omega$。仍用 [U59](U59-continuous-row-Hermite.md) 的 $\Gamma_R,L_R,F,\alpha,k$。对任意 $c>0$ 先取该稿的 $T_{\rm cut}=1+c$，于是
$$
           0\le\psi=c\alpha-c v k^2/(1+c k)\le c\alpha
$$
且 U59 (4) 的 $\Pi$ 非负。记其系数为 $a_0,b_0,d_0,E$，置 $D=d_0+c h$，$u_*=(H^K)_{11}$。由 U59 (6)，除仿射项外
$$
 \Pi(X)\equiv D X^K+E X^{K+1}
               +\int\psi(v)\frac{X^2}{X+v}\,d\mu_0(v),\qquad
 d\mu_0(v)=\frac{\sin(\pi e)}{\pi} v^e dv.
$$
取 $j=[t,t,1]X^K,\ k_0=[t,t,1,1]X^K,\ \ell=K t^{K-1},\
 d\eta=v^2 d\mu_0/((v+t)^2(v+1)^2)$，同 U60 §1。合流双零给出
$$
 D j+E(j+\ell)=-\int(1+v)\psi\,d\eta,\qquad
 D k_0+E(j+k_0)=\int\psi\,d\eta .
$$
有 $0<k_0\le e,\ \ell\le2t$（$K t^e$ 随 $e$ 减），$j\ge1+2te$：确实
$j=(1-t^K-Kt^{K-1}(1-t))/(1-t)^2$ 关于 $e$ 凹，因为其二阶导符号为
$-[(K(1-t)+t)(\log t)^2+2(1-t)\log t]$，用 $t<4/49$；两端值为 $1,1+2t$。于是 $J=j^2-k_0\ell\ge j$，且
$$
 \begin{split}
 -D&=\frac1J\int[2j+k_0+\ell+(j+k_0)v]\psi\,d\eta,\\
 E&=\frac1J\int[j+k_0(1+v)]\psi\,d\eta,\qquad -D\ge E\ge0 .
 \end{split}
$$
由 $\alpha\le\omega/(1+v)+t^2/v,\ d\eta\le d\mu_0/(1+v)^2$，得到
$$
                    -D\le 2c[e\omega+(1+t)t^2].                      \tag{7}
$$
具体地，后一测度对 $1,(1+v)^{-1},v/(1+v),1/v$ 的积分依次为 $e,e(1-e)/2,e(1+e)/2,1-e$（Beta 积分）。$\omega e$ 的系数分子为
$(3-e)j/2+k_0+(1-e)\ell/2\le2j$，$t^2$ 的为 $(2-e)j+k_0+(1-e)\ell\le2(1+t)j$。

现在证明 U59 的 $\sigma\ge0$。令 $y=(\sqrt\omega,\sqrt{(1-\omega)t})^T$，
$u_c=y^*(\operatorname{diag}(1,t)+c yy^*)^{K-1}y$。由 U59 (6) 的仿射项和 $\Pi'(t)=0$，
$$
 q h^K\sigma
 =u_c-u_*-D(\ell+u_*/h)-q t^K E
       -\int\psi(v)\frac{t(t+2v)}{(t+v)^2}\,d\mu_0(v).
$$
中间两项合计非负，因为 $-D\ge E\ge0,\ u_*/h\ge t^{K-1}$。对 $X^{K-1}=\int X^2/(X+v)\,d\mu_0(v)/v$ 用秩一求逆恒等式，
$$
 u_c-u_*= c\int\left(\frac{h^2}v-\frac{v k^2}{1+c k}\right)d\mu_0
 \ge c\int\alpha(v)\frac{h+vk(v)}{v}\,d\mu_0 .
$$
因 $h+v k\ge t+vt/(t+v)\ge vt(t+2v)/(t+v)^2$，足以支付最后的积分。所有积分在零端及无穷端均收敛，化简前保留抵消项。

再记 $M_0=(H^q)_{11}$。用 U59 (8) 在参考点取等和 U60 §3 的 $L_H(0)\ge h u_*$，有
$$
 \frac{\Gamma_H(1+c)}{qc^2}-\sigma h^q
  =\frac{1+t^q}{qc^2}+\frac{M_0}c+E M_0+(1+D/h) h u_*
                      +(1+c)(L_H(0)-h u_*).                         \tag{8}
$$
此节没有假设 $D/h$ 为正，以下只在匹配点控制其大小。

## 4. 匹配点的谱几何

令 $H_x=\operatorname{diag}(\sqrt x,1)H\operatorname{diag}(\sqrt x,1)$，两谱值为 $\lambda_+>\lambda_->0$，$D_K=(\lambda_+^K-\lambda_-^K)/(\lambda_+-\lambda_-)$。按 U61 §2 选 $x=1+c>1$ 使
$\sqrt x L_{11}/L_{21}=V_{11}/V_{21}$，其中 $H_x^K=LL^T$ 为下三角正对角分解。该节的匹配点存在性和 $B_x$ 公式**不需**大行条件：用 $x=1$ 比值为严格加权平均、无穷处比值趋无穷即可。写 $B_x=\lambda_--\lambda_-^K/D_K$，则
$$
 \begin{split}
 \frac{(H_x^K)_{11}}{D_K}
 &= x h-B_x=g\,V_{11}/V_{21}
    =(1-t)\left(\omega+\frac{z}{1-z}\right),\\
 \lambda_+-1+\frac{\lambda_-^K}{D_K}
 &=\frac{(1-t)z}{1-z}\le z,\qquad
 (\lambda_+-1)(\lambda_+-x t)=c\omega(1-t)\lambda_+ .               \tag{9}
 \end{split}
$$
第二行用 $\lambda_++\lambda_-=xh+l$ 及特征多项式；$z\le b\le t$。由 $H^{1/2}\operatorname{diag}(x,1)H^{1/2}$ 在原最大谱方向取 Rayleigh 商知 $\lambda_+\ge1+c\omega$。亦有 $\lambda_+\le1/(1-b)$，$\lambda_-=xt/\lambda_+\le xt$。令 $M=x s$，$j_x=\lambda_-/\lambda_+\le M s$，则
$$
 \frac{\lambda_-^K}{D_K}
 =\frac{(xt)^K}{\lambda_+^{2K-1}}\frac{1-j_x}{1-j_x^K}
 \ge b M^K(1-b)^5\max\left\{\frac1K,\frac1{1+Ms+M^2s^2}\right\} .
$$
这里 $K\le3$。由 (9) 及 $z\le b$，得 $M^K\le K/(1-b)^5<2^K$（$K/2^K\le1/2,\ b\le4/49$），故 $s<M<2$，并且
$$
    c\omega\le b\left(1-\frac{M^K(1-b)^5}{1+Ms+M^2s^2}\right).         \tag{10}
$$
因 $h\ge t$，用 (3)、(5)、(7)、(10) 得
$$
                 (1+c)(1-\tau)-D/h<3/4 .                             \tag{11}
$$
确实 $(1+c)(1-\tau)\le M\mu$，$b/t=a$ 且 $ct=s(M-s)$。

还需控制质量余项。由 U60 (8) 所用的逐列行列式估计
$\Delta\le (H^K)_{12}(\sqrt{hl}-g)/2\le\sqrt{\omega h}/2$，从 (10) 得
$$
 c^2\Delta\le\tfrac c2\sqrt{c\omega\,(ct+c\omega)}
     \le\tfrac c2\sqrt{t(2s+t)}<1 .
$$
最后用 $cs<2,\ s<2/7$。于是由 (8)、(11)，
$\Gamma_H(1+c)/(qc^2)-\sigma h^q>1/(qc^2)>\Delta/4$。同时 $\beta=d_0/h=D/h-c$，故 $(1+c)\tau+\beta>1/4$。在 U59 (10) 用 $a_*/q\ge\tau\Delta$、$\sigma\ge0$、$D_1\ge0$、$m_*+\zeta=1$ 可得
$$
       F(x)>\frac{q c^2}{4}\Delta .                                  \tag{12}
$$

## 5. 三角上界的相反约束

另一方面 [U49 §4](U49-upper-near-three.md) 的匹配三角测试和 U59 §4 的行 Hölder 给
$$
 F(x)\le q\Delta\,P_x,\qquad
 P_x=\frac{(xt)^K}{v_*(H_x^K)_{11}},\qquad v_*=(H^K)_{22}\ge1-\omega .
$$
该测试只需 $2<p<3$ 下的三角上界、列接触和匹配比值，不需 $p$ 趋于 $3$。谱 Jensen 给 $P_x\le(1-g^2/(hl))^K l^K/v_*\le1$，故由 (12) 有 $0<c<2$。记 $B=x^K r/z$。由 (2)、(6)，
$$
   B\le\frac{27(d-\delta)}{q(1-2w_*)}<1-t,\qquad
   (1-xt)(1-t-B)\ge H_0>0 .
$$
又由 (9)，$D_K\ge\lambda_+^{K-1}\ge1$，$\lambda_-\le xt$，故
$$
 (1-t)z\le\lambda_+-1+\lambda_-^K/D_K
       \le \frac{c\omega}{1-xt}+x^K r,\qquad
          c\omega\ge H_0 z .
$$
结合 (2) 的权关系有
$$
      H_0 z\le c\omega\le c\,\frac{w_*}{1-w_*}\frac{z^2}{r},
       \qquad B\le \frac{c w_* x^K}{(1-w_*)H_0}.
$$
据 (9)，$(H_x^K)_{11}\ge(1-t)(\omega+z)$，从而
$$
 P_x\le\frac{B}{(1-w_*)(1-t)(1+\omega/z)}
   \le\frac{c^2 w_*}{(1-w_*)^2(1-t)H_0}\frac{(1+c)^3}{c+H_0}
   <\frac{c^2}{4}.
$$
最后因为 $(1+c)^3/(c+H_0)$ 在 $[0,2]$ 的最大值在端点（导数符号为 $2c+3H_0-1$），可用 (6)。这与 (12) 矛盾。

## 6. (4)–(6) 的有限覆盖及可重放证书

脚本 [check_U62.py](check_U62.py) 仅用 Python 整数、有理数和整数平方根，启用断言运行 python3 -I check_U62.py。对 $(s,e)$ 两个初始闭矩形 $[0,2/7]\times[0,1]$ 和 $[2/7,1/2]\times[0,1]$ 逐层四分。下述所有上界均针对整个小闭矩形内的实际参数，不把 $s=0$ 或 $e=0,1$ 当成需要除法的实际点。写小盒为 $[l_s,S]\times[l_e,E_e]$。

1. 因 $0\le s\le1$，用 $l_s^{E_e}\le a\le S^{l_e}$。二进制有理指数按位取平方根再乘积，各次按分母 $2^{28}$ 向外取整（上界每次平方根取整数下整加一，乘法取上整），$0^0$ 作一。得 $a_-\le a\le a_+$，继而 $b_-=l_s^2a_-,\ b_+=S^2a_+$。
2. 取 $\bar\varepsilon=E_e(1-l_e)(13+E_e)/(60(1+l_e))$。在首矩形中对 (3) 第二项以上端 $S,E_e,a_+,b_+$ 替入各正项和减项分母中的乘积；分子方括号取 $a_+ E_e-l_s(1-a_+^2)/(1-l_s^2)$。若 $l_s>0$，再与 $\bar\varepsilon/l_s$ 取小，记所得 $\mu_+$。取 $E_*=\min(\bar\varepsilon,\mu_+ S)$；第二矩形只取 $E_*=\bar\varepsilon$。仅当 $E_*<1/10$ 才接受此盒。故 $\sqrt\tau\ge1-10E_*/19$，取
$$
 \delta_-=(1-10E_*/19)(1-b_+^2),\quad
 d_+=1+\frac{S^2(1-b_-^2)}{1-S^2},\quad Y=d_+-(3+l_e)b_- .
$$
若 $Y\le\delta_-$ 则 (1) 不可能，记作 gap 叶。第二矩形全部如此，证明 (4)。
3. 首矩形其他接受叶令 $w_+=(Y-\delta_-)/(2Y)\ge w_*$，在 $H_0$ 的定义中以 $S^2,d_+,\delta_-,3+l_e,w_+$ 分别代 $t,d,\delta,q,w_*$ 得下界 $H_-$。仅当 $w_+<1/2$、括号正、$H_->0$ 且 (6) 以 $H_-,w_+,S^2$ 替代仍成立才继续。
4. 证 (5)。在 $0\le M\le1$ 和 $1\le M\le2$ 两段，分别令 $(i,j)=(3,1),(2,2)$，故 $M^K\ge M^i$。用 (5) 前提括号非负及 $M\ge s$，左侧至多
$$
   A_1+B_1 M-C_j M^i,\quad
   A_1=2 E_e a_+-2(1+S^2)S l_s,\quad B_1=\mu_++2(1+S^2)S,\quad
   C_j=\frac{2E_e a_+(1-b_+)^5}{1+j S+j^2 S^2}.
$$
两段取端点或唯一正驻点。三次段若驻点在内则查 $3/4>A_1$ 及 $4 B_1^3<27 C_1(3/4-A_1)^2$，二次段若驻点在内查 $B_1^2<4 C_2(3/4-A_1)$。两段上界均严格小于 $3/4$ 方可记为 stretch 叶。
5. 未接受盒必须拆成四个完整子盒，无未决分支，且复查每个初始盒的叶面积和为一。重放得首矩形 $1036$ 叶（$679$ gap 及 $357$ stretch，最大深度 $8$），第二矩形 $121$ 个 gap 叶（最大深度 $6$）。所有非严格边界由整盒估计覆盖，真正极值的 $\omega,\omega',s$ 均为正；不要求其一致离零。
