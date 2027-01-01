# 一张分母矩阵造成的重除子和两个完全相同的商

工作手证，接 [移开泛点](./nodal-move.md)。$R$ 为含 $\mathbb C$ 的 Noether 正规整环。$V$ 有限自由秩 $n$，$X,Y$ 为 KS 236 的节点交换对，$\det X\ne0$。在分式域上取 $U=X^{-1}Y$。记
$$
     W=V+UV,\quad D=V\cap U^{-1}(V),\quad
     q:W\twoheadrightarrow M=W/V .
$$
$U^{-1}(V)$ 只表示逆像。$W,D$ 均为满秩格，且都对 $U$ 稳定，因为 $U^2=U-X$。$XW\subseteq D$，由 $XV,YV\subseteq V$ 及 $UX=Y,\ U^2X=Y-X^2$ 可知。

## 一　两个商

由定义 $M=qUV$，且 $qU^2=qU$。因此
$$
      W/D\xrightarrow{\sim} M\oplus M,\qquad
           w\longmapsto\big(q(1-U)w,qUw\big).                   \tag{1}
$$
核恰为 $D$。$Uw$ 的像为 $(0,qUw)$，$(1-U)w$ 的像为 $(q(1-U)w,0)$。令 $w$ 在 $V$ 中变化两边都取满。$U$ 在此商上为 $\operatorname{diag}(0,1)$，而 $V/D$ 为和零的反对角。特别 $W/V$ 和 $V/D$ 是同一份模。

写 $A=R[T,T^{-1}]$，下标 $T$ 表扩到 $A$。令 $\mathcal P$ 为 KS 235 式 (5) 的像。节点线丛解释给出实际模同构
$$
   \mathcal P \simeq
    \ker\big[W_T \xrightarrow{\,q(1-U)+T^{-1}qU\,} M_T\big].      \tag{2}
$$
具体把 KS 235 的 $l\otimes v$ 送至 $l(U)v$，由 (1) 和 $l(1)=Tl(0)$ 知确实落在核中。逆取 $w$ 到 $\sum_i l_i\otimes m_i(U)w$，这里 $l_i,m_i$ 正是 KS 235 第二节的两对多项式。由 $m_i(1)=T^{-1}m_i(0)$ 与核条件，$q m_i(U)w=0$，故第二项在 $V_T$ 中。复合为恒等由 $\sum l_i m_i=1$ 及 $m_i l$ 在节点函数环中给出。

这说明任取 $\Delta\in\operatorname{Hom}_R(W,D)$，令 $U'=U+\Delta$，仍有
$$
     X'=U'(1-U'),\qquad Y'=U'X'
$$
在 $V$ 上给一份节点交换对，所得 Laurent 投射模与原来**同构**。因为 $U'$ 在 (1) 上的作用不变，$X'W\subseteq D$，且 $V+U'V=W$。前一段的直、逆公式不要求 $X'$ 有逆。若需要保持给定理想 $\mathfrak a$ 上的喷射，只在 $\mathfrak a\operatorname{Hom}_R(W,D)$ 内取 $\Delta$ 即可。

## 二　带号非扭必有整份重除子

$M$ 在任一素除子 $\eta$ 处有限长，记长度 $m_\eta$。由 $XW\subseteq D$ 及 (1)，在每个离散赋值环上
$$
       v_\eta(\det X)=\ell_\eta(W/XW)\ge
                  \ell_\eta(W/D)=2m_\eta .                    \tag{3}
$$
如果所有 $m_\eta$ 都为零，那么 $UV\subset V$ 可由高度一素点检验，因为 $V$ 自由、$R$ 正规。此时 $M=0$，$\mathcal P$ 按 (2) 自由。特别当 $\det X$ 的有效除子约化时，一定有**实际自由性**。

即使有重除子，若 $M$ 有有限投射维数，则 $\mathcal P$ 的约化类也整零。因为 $W$ 也有有限投射维数，在 (2) 的短正合列及 $0\to V\to W\to M\to0$ 中相减即可。事实上在 $T=1$ 与 $T$ 任意时右端都是同一模的常值延拓，(2) 的最后箭头由 (1) 满射。用于 KS 231 的 $R$ 时，若向 $V$ 加带号数据，只要约化类已整零，带号和自然整零。

不应把这些反向读成重除子已经足够产生非扭元。例如取 $R$ 上普通标量 $U=uI$，$u$ 为非零非单位，$1-u$ 为单位。秩任意大时重数很高，仍有 $M=0$。
