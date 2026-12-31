# 三十维整格的全部有限约化

手证。保留[第三十四份](./34-mordell-weil.md)的开集与三维体族，下标系数群 $A$ 取 $\mathbb Z$ 或任意 $\mathbb Z/n$，$n\ge2$。令
$$
   \Lambda=H^2(T,\mathbb Z),\qquad V=h_T^\perp\subset\Lambda,\qquad
   L=H^1(B,j_*\mathbb V_{\mathbb Z}) .
$$
这里忽略统一 Tate 记号。以下计算特别包含二和八的倍数，不将 $h^3$ 或 $h^2$ 当作整纤维生成元。

## 从余维二总空间限制得出整商

记 $a:E_T\hookrightarrow Z$，$p:E_T\to T$，$U_\alpha=a_*p^*\alpha$。纤维限制的次数为
$$
 \deg_F U_\alpha=(\alpha,h_T),\quad
 \deg_F[\widehat P_i]=1,\quad \deg_F h^2=8 .
$$
这是将相应一维纤维循环与超平面相交所得。令
$$
 L_0=\left\{(\alpha,n_0,\ldots,n_8,m)\in\Lambda\oplus\mathbb Z^9\oplus\mathbb Z:
                  (\alpha,h_T)+\sum n_i+8m=0\right\}.
$$
则
$$
 L\simeq L_0/\mathbb Z(h_T,0,-1),\qquad
                   H^1(B,j_*\mathbb V_{\mathbb Z/n})\simeq L/nL .          \tag{1}
$$
代表元取 $U_\alpha+\sum n_i[\widehat P_i]+mh^2$，一致关系 $U_{h_T}=hE_T=h^2-hb$ 在商里为零。

下面核对所有系数的细节。$H^4(Z,A)$ 由整数约化，因为 $H^5(Z,\mathbb Z)=0$。对第三十一份删去的整三维纤维，Gysin 已给 $H^5(F,\mathbb Z)=0$、$H^6(F,\mathbb Z)=\mathbb Z$，因而 $H_5(F,A)=0$ 且 $H_6(F,A)$ 由基本类生成。经过环境节点的情形，用严格变换和例外四维二次曲面的并。严格变换中加入的例外 $Q^2$ 的 $H_5,H_6$ 为零，故相对正合列仍给相同结论。$Q^2$ 的基本类在例外四维二次曲面中为超平面平方，即中次整格的 $(1,1)$，在任意 $A$ 下仍给单射。由 Mayer–Vietoris，整张并的五维同调为零，六维同调仍由严格变换与例外超平面截面的基本类生成。因此
$$      H^4(Z_B,A)=H^4(Z,A)/\langle b^2,E_p^2\rangle_A . $$
以上使用三维体为 $F$，$E_p$ 表示来自 $\widehat Y$ 的例外二次曲面。

其余节点处的消失球整本原，且三次交配对单模。因此对每个 $A$，其对偶泛函仍能取一。缩球正合列和 Picard–Lefschetz 公式给
$$ R^3 f_{B*}A=j_*\mathbb V_A,\qquad R^i f_{B*}A=A\quad(i=0,2,4,6) , $$
一、五次为零。局部不变量在坏素数处仍由整数约化。用 $\widehat P_0$ 的四次类作永久循环，乘它从 $R^2$ 到 $R^6$ 是同构，因为直线次数一，从 $R^3$ 出发则去到零。所以二阶微分 $(p,3)\to(p+2,2)$ 在全部系数下同时为零。这里的直线替代了乘超平面平方所得的八倍。其余需要的常层由 $1,h,[\widehat P_0],h[\widehat P_0]$ 给出永久生成元。$B$ 为删点后的射影平面，$H^1(B,A)=H^4(B,A)=0$，$H^2(B,A)=Ab$。于是
$$
 H^1(B,j_*\mathbb V_A)=
       \ker[H^4(Z,A)\to A,\ \deg_F]/
                         \langle b^2,E_p^2,hb\rangle_A .                   \tag{2}
$$
由沿 $T$ 吹起的整直和式，先模 $b^2$ 正好删去 $E_T^2$ 坐标，再模 $E_p^2$ 和 $hb$ 即得 (1)。次数映射整可分裂，最后一条关系也本原，故约化不添额外商。

## 两种不同的整商

写 $\mathcal L=\{n\in\mathbb Z^9:\sum n_i\in8\mathbb Z\}$，以 $\alpha=0$ 的代表元嵌入 $L$。由 (1) 直接得到
$$
 0\to V\to L\longrightarrow\mathbb Z^9\to0,\qquad
 0\to\mathcal L\to L\longrightarrow\Lambda/\mathbb Z h_T\to0 .
$$
第一串取 $n$，利用 $(h_T,\Lambda)=\mathbb Z$。第二串取 $\alpha\bmod\mathbb Zh_T$，利用 $n_0$ 消去任意余数。两个子格都本原而且互相正交，但同时取直和的指数为八。事实上 $L/(V+\mathcal L)$ 由 $\sum n_i\bmod8$ 识别。

取[第三十二份](./32-gram.md)的型，则 $V$ 部分为原始格的负，$\mathcal L$ 部分判别数 $404600$。全格的判别数为
$$                         8\cdot404600/8^2=50575=7\cdot85^2 . $$
所以在二处恰好消掉了全部判别因子。这里两个整商的区别在下一份会直接出现在可构造的挠扭子上。
