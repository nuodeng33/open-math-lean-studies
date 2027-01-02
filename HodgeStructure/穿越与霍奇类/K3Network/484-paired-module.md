# 在代数反身模内保住两份赋值，再取一对真正的截面

沿 [483](./483-return-class.md)，设 $m\in J$ 是正整数。置 $\mathfrak m$ 为 $R$ 的极大理想，$I_*=(a,XY)\subset R$，以及
$$
   M_0=H,\qquad
   M_r=I_*^r\oplus I_*^{r-1}\eta\subset H
                           \qquad(r\ge1).
$$

**目标。** 构造 $P,Q,P',Q'\in R$，满足
$$
                 P P'=Q^2-\Phi\Delta(Q')^2,
             \quad P,P',Q\in I_*^m,\quad Q'\in I_*^{m-1},              \tag{1}
$$
并在写齐次最低项时有
$$
     P\equiv e a^m\bmod\mathfrak m I_*^m,\qquad
         [ (XY)^{m-1}]Q'\ne0
               \quad\text{于 } I_*^{m-1}/\mathfrak m I_*^{m-1}.        \tag{2}
$$
$e\in\mathbf C^\times$。这里 $I_*^r$ 的首系数按 $a^{r-j}(XY)^j$ 的序列计算，这些单项式在模极大理想后成基，在完成的正则参数系中直接比较即可。

## 一　原环的配对

取 $H$ 上的秩一反身分式模 $L=\mathcal O_H(D)$ 使
$$
                   \widehat L\simeq\mathcal O_{\widehat H}(mD_+).
$$
$D+\tau D$ 从 $R$ 上的范数除子拉回，在二次扩张的余维一各赋值上按分歧指数和剩余次数即知。$R$ 正则，故此除子是某个 $d\in\operatorname{Frac}(R)^\times$ 的主除子。于是有 $H$ 值配对
$$
                         B(s,t)=d\,s\,\tau(t)\qquad(s,t\in L).
$$
它对 $R$ 双线性，自配在 $R$ 内。在完成中按上面的指定同构写成
$$
                    B(s,t)=\epsilon a^m s\,\tau(t),\qquad
                               \epsilon\in\widehat R^\times.         \tag{3}
$$
确实两份秩一分式模的同构在泛点是乘分式。把它及其共轭代入后，新系数的除子是 $mD_++mD_-$，与 $a^m$ 同除子。它被 $\tau$ 固定，故单位在 $\widehat R$ 内。

直接在原模内取
$$
                 L'=\{s\in L:B(s,L)\subset M_{\lceil m/2\rceil}\}.
$$
这是有限个**线性**条件，以 $L$ 的有限组 $R$ 模生成元测试即可。因此平坦完成后正给完成上的相同约束。

## 二　完成上的两枚整值赋值

对 $\widehat R$ 在参数 $(a,X)$ 上取总阶赋值，即将其余参数保留作系数，读最低 $a,X$ 次数。它在分式域上良定，因为相应分次环是整环。在 $\widehat H$ 的任一 $v_0+v_1\rho$ 上置
$$
              \nu_X(v_0+v_1\rho)=
                    \min\{\nu_X(v_0),1+\nu_X(v_1)\}.
$$
这仍给出赋值，因为关系的初式 $\rho^2=Y^2 X(X-a)$ 在系数域上不可约，故按所给权的分次环仍整。取 $(a,Y)$ 则有对称的赋值 $\nu_Y$，关系初式为 $\rho^2=X^2Y(Y+a)$。两份都对 $\tau$ 不变。因
$$
              (a,X)^r\cap(a,Y)^r=(a,XY)^r
$$
在幂级数中逐单项式成立，故在 $\widehat H$ 内两份赋值同时至少 $r$ 就是属于 $\widehat M_r$。

令 $m=2l+e_0,\ e_0\in\{0,1\}$。在 $\widehat L$ 内每个 $t$ 对这两份赋值都至少为 $-l$，因为 (3) 的自配正则。这个下界能同时取到。置
$$
          N=XY+\tfrac{X-Y}2\,a,\qquad
          \delta=\tfrac{X+Y}2,\qquad N^2-\rho^2=\delta^2 a^2 .
$$

则 $t_2=(\rho+N)/a^2$ 在 $D_-$ 处正则，因在那里 $\rho-N$ 为单位，在其它位置至多沿 $D_+$ 有二阶极，故 $t_2^l\in\widehat L$。该幂的两份赋值各为 $-l$。于是
$$
        \widehat L'=\{s\in\widehat L:\nu_X(s),\nu_Y(s)\ge0\}.          \tag{4}
$$
一边是直接用 (3)，另一边以 $t_2^l$ 代入得 $m+\nu(s)-l\ge\lceil m/2\rceil$。特别
$$
                           B(L',L')\subset M_m                        \tag{5}
$$
由 (4)、(3) 及忠实平坦性成立。

## 三　同时选两枚原环元素

按 (4) 在 $\widehat L'$ 中取
$$
                     s_0=1,\qquad
        t_0=(XY)^l t_2^l \big((\rho+XY)/a\big)^{e_0}.
$$
两份沿 $D_-$ 都无极点，后一份至多在 $D_+$ 有 $m$ 阶极，两枚赋值都非负。取真元素 $s,t\in L'$ 分别与它们模 $\mathfrak m\widehat L'$ 相同。用
$$
               P=B(s,s),\qquad P'=B(t,t),\qquad
                 Q+\eta Q'=B(s,t)
$$
给出 (1)。范数等式由泛点相乘即知，三份理想归属用 (5)。

再由 (5)，三份配对在模 $\mathfrak m\widehat M_m$ 后均可用原先 $s_0,t_0$ 计算。于是 $P$ 的首项为 $e a^m$，$e=\epsilon(0)$。另
$$
          B(1,t_0)=
              \epsilon (XY)^l(N-\rho)^l(XY-\rho)^{e_0}.
$$
在 $a=0$ 后取 $\rho=+XY,-XY$ 分别得到零和
$\epsilon 2^{l+e_0}(XY)^m$。作差，因 $\eta=c\rho$ 且 $c(0)=1$，得到
$$
                   [ (XY)^{m-1}]Q'=-e\,2^{l+e_0-1}\ne0 .
$$
这是 (2)。这里只做了一次有限模的剩余类选择，所得 (1) 在原代数局部环内精确成立，未对含未知系数的二次式方程使用形式逼近。
