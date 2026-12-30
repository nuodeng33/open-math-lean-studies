# 一张四次类何时足以恢复所有幂

这是 [末端核验](REVIEW.md) 中内部投影判据的加强。下面是纸面论证。矩阵和 Clifford 代数中的若干环节另有 Lean 核验。本文不假设某个任意 Hodge 张量已经代数，也不声称已为每个周期构造了所需代数循环。

## 一　只用两个对易式的刚性

设 $A$ 为复阿贝尔簇，$W=H^1(A,\mathbb Q)$，$D=\operatorname{End}_{\mathbb Q}(W)$。设有非退化有理 K3 型空间 $(V,Q)$、Hodge 嵌入 $E:V(1)\to D$ 与 $\kappa\in\mathbb Q^\times$，满足

$$
                    E(v)^2=\kappa Q(v)I .
$$

取正交单位周期基 $x,y$，写 $a=E(x)$，$b=E(y)$。记作用在 $W_{\mathbb R}$ 上的 Hodge 圆微分为 $J$，则 $J^2=-I$。周期平面的转角为两倍，按使下式成立的次序取 $x,y$，于是

$$
     [J,a]=-2b,\qquad [J,b]=2a .
$$

令 $r=\kappa^{-1}ab$。由 $a^2=b^2=\kappa I,\ ab=-ba$ 得 $r^2=-I$ 且有同样的两个对易式。余项 $z=J-r$ 交换 $a,b$，因而交换 $r$。比较两个平方有 $z^2+2rz=0$。用 $a$ 共轭，$r$ 变号、$z$ 保持，故 $z^2-2rz=0$。相减并用 $r$ 可逆得 $z=0$。因此连重数空间的圆作用都已确定，不必额外假定没有其它圆作用。

实周期基不必有理。一个有理端同态若交换全部有理偶乘积 $E(v)E(v')$，经实线性延拓便交换 $J$，所以是 Hodge 自同态，用阿贝尔簇的有理自同态可实现。

## 二　任意维的全部端同态

对有理正交基写 $E_i=E(e_i)$，$\nu_i=\kappa Q(e_i)\ne0$，$d=\dim V$。记 $Z_0$ 为交换所有 $E_i E_j$ 的有理端同态空间。

- 若 $d$ 偶，由 [共同交换子分解](KSFinalCentralizer.lean) 得 $D=\sum_S D_S Z$，其中 $D_S$ 是 $E_i$ 的按序乘积，$Z\subset Z_0$。
- 若 $d$ 奇，取一个指标 $0$，其余 $d-1$ 个生成元改为 $F_i=E_i E_0$。它们仍两两反交换，平方 $-\nu_i\nu_0 I$。共同交换子恰等于 $Z_0$，因为任意两个非零指标的乘积都可由 $F_i F_j=-\nu_0 E_iE_j$ 恢复。再次使用偶数个生成元的分解。

从而 $D$ 是有限份 $V(1)^{\otimes \ell}$ 通过
$v_1\otimes\cdots\otimes v_\ell\mapsto E(v_1)\cdots E(v_\ell)z_j$
的像之和，$z_j$ 取 $Z_0$ 的有理基。偶维取 $\ell\le d$ 即可，奇维直接用偶乘积取 $\ell\le 2(d-1)$ 即可。此处只需满射，不要求写上述单项式时所选的基保持 Hodge 分解。

这是 Hodge 满射。用可极化有理 Hodge 结构的半单性，原来每个 $D^{\otimes k}$ 中的 Hodge 张量都有一个 Hodge 原像。只需存在一个原像，无需把所选右逆宣称为代数对应。若迹正交投影 $P:D\to E(V)$ 是代数类，[末端核验第二节](REVIEW.md) 的交替积、同次数迹配对、Zarhin 分块和不变量论仍逐字适用，因为它们仅用反交换关系和 Hodge 嵌入。所得原像在 $E(V)$ 的张量幂内已代数。最后施乘法与 $z_j$ 送回即可。

反向由 $P$ 本身是有理 Hodge 张量立即得到。因此对任意这样的 $A$ 都有

$$
  \mathrm{HC}(A^k)\ \text{对所有}\ k\ge1
             \quad\Longleftrightarrow\quad P\ \text{代数}.
$$

## 三　从一个四次类恢复 $P$

先设 $W$ 有非退化有理交替 Hodge 配对 $C$，使每个 $E(v)$ 都对 $C$ 自伴，即 $E(v)^t C=C E(v)$。记 $\lambda=\dim W>4$。矩阵 $P_i=C E_i$ 反对称，视为二形式。设

$$
                 \Omega=\frac12\sum_i\nu_i^{-1} P_i\wedge P_i .
$$

这是 $V$ 的逆配对与两次 $E$、$C$ 及外积的整体缩并，不依赖正交基。它为有理 Hodge 张量。严格说 $\Omega\in\bigwedge^4 W^\vee$；用一次极化同构并调整 Tate 扭转把它视作 $H^4(A,\mathbb Q)$ 中的 $(2,2)$ 类。等价地可在对偶阿贝尔簇上解释后由等源搬回。$C$ 及其逆作为 Hodge 二张量都代数可用，无须 $C$ 本身是正极化。

给定 $C$ 自伴 $X$，置 $Y=XC^{-1}$，则 $Y^t=-Y$。定义
$M_{ab}=\sum_{c,d}\Omega_{abcd}Y_{cd}$。由

$$
 \Omega_{abcd}=\sum_i\nu_i^{-1}
    (P_{i,ab}P_{i,cd}-P_{i,ac}P_{i,bd}+P_{i,ad}P_{i,bc})
$$

可见第一项缩并为 $-P_i\operatorname{tr}(E_iX)$，后两项各为 $P_iYP_i$，各带 $\nu_i^{-1}$。故

$$
  T(X)=-C^{-1}M=
     \sum_i\nu_i^{-1}\operatorname{tr}(E_iX)E_i
                      -2\sum_i\operatorname{Ad}(E_i)X .
$$

写 $S=\sum_i\operatorname{Ad}(E_i)$，则 $T=\lambda P-2S$。每个共轭作用是相互交换的对合，保持迹配对与 $C$ 自伴部分。$S$ 在各 $E_i$ 上按 $2-d$ 作用，并保持迹正交补。在该补中 $T$ 的特征值属于 $\{-2d,-2d+4,\ldots,2d\}$，且可对角化。在 $E(V)$ 上则为 $\lambda+2d-4>2d$。于是

$$
  p(t)=\prod_{j=0}^{d}(t-2d+4j),\qquad
  P(X)=\frac{p(T)}{p(\lambda+2d-4)}
        \left(\frac{X+C^{-1}X^tC}{2}\right).
$$

最后的自伴化可用于任意 $X$，因为 $E_i$ 自伴、反自伴空间与全部 $E_i$ 在迹配对下正交。若 $\Omega$ 代数，上式以代数缩并和有理线性组合恢复 $P$。反向若对所有幂的 HC 成立则 $\Omega$ 代数。特别地

$$
  \Omega\ \text{代数}
   \quad\Longleftrightarrow\quad \mathrm{HC}(A^k)\ \text{对所有}\ k\ge1 .
$$

当 $\lambda\le4$ 时，不能直接使用上述分母。对任意 $E$，可以换到 $W\oplus W^\vee(-1)$，取自然交替配对和 $\operatorname{diag}(E(v),E(v)^t)$。它仍是 Hodge 嵌入，满足相同 Clifford 等式，并且对新交替配对自伴。用极化将此模型识别成 $A^2$ 的一次上同调。若维数仍不超过四，再倍增一次。因此在任意上述模型上，至多要 $A^4$ 上的单个四次类；在 $\dim W>2$ 时至多要 $A^2$。

## 四　正则模型无需倍增

在 $W=C^+(V)$，$\dim V=d\ge4$，选非各向同性 $u$ 并设 $E(v)x=vxu$。由 $u^\perp$ 非退化，可在其中取相互正交、平方不为零的有理 $p,q$。置 $h=pq$，则 $h$ 可逆，反序 $\bar h=-h$，且 $h$ 与 $u$ 交换。令 $\tau(z)$ 为左乘 $z$ 在**全** Clifford 代数上的迹。它循环，且 $\tau(\bar z)=\tau(z)$。后一式可从正交单项式基直接看出，非空单项式左乘将指标集合变为与其取对称差，没有对角项；空单项式乘恒等。正交基亦给出 $\tau(\bar x y)$ 在偶部非退化。于是

$$
                 C(x,y)=\tau(\bar x y h)
$$

在偶部是有理非退化交替配对。左乘周期圆元 $g$ 时 $\bar g g=1$，故 $C$ 保持。对于 $v$ 有

$$
 C(E(v)x,y)=\tau(u\bar x v y h)
           =\tau(\bar x v y u h)=C(x,E(v)y).
$$

这里没有要求 $p,q,u$ 是 Hodge 向量。$\lambda=2^{d-1}>4$，故无需倍增即可在 $A$ 本身取得第三节的判据。

## 五　结论与缺口

在给定 Clifford 结构下，一张四次类能否代数实现对所有幂有确定后果。一般的四次 Hodge 类仍无代数实现定理。本记录没有由算子谱分离推出起始循环存在，也没有把 $E(V)$ 与某张外部 K3 曲面上的实际类以代数对应联系起来。特别是 rank 21 的原始问题仍需要新几何。
