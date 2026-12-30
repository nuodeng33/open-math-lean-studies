# 07　一对秩一元如何决定整个不可约 Lie 代数

本节是为[素数二](./08-节点处把素数二也传给所有高层.md)准备的线性代数。以下在代数闭的特征零域中工作。

**引理。** 设 $\mathfrak l\subseteq\mathfrak{sl}(V)$ 不可约地作用在 $V$ 上，且含两个平方为零的秩一元 $E,F$，满足 $\operatorname{tr}(EF)\ne0$。则 $\mathfrak l$ 为全特殊线性代数，或某个交替型的全辛代数。

## 一　按两维块剥开

将 $F$ 缩放使 $\operatorname{tr}(EF)=1$。两个秩一元的像张成二维空间 $L$，公共核 $U$ 是它的直和补。它们在 $L$ 上产生 $\mathfrak{sl}(L)$，在 $U$ 上为零。写 $\omega$ 为 $L$ 上的非退化交替型。

对 $\mathfrak{sl}(L)$ 分解 $\mathfrak l$，存在
$$
    \mathfrak r\subseteq\operatorname{End}(U),
      \qquad M\subseteq U\oplus U^\vee
$$
使 $\mathfrak l$ 恰为下列三部分的直和：

* $L$ 上的 $\mathfrak{sl}(L)$。
* 对角块 $Z_D=\operatorname{diag}(-\operatorname{tr}(D)I_L/2,D)$，其中 $D\in\mathfrak r$。
* 非对角块
$$
          X_e(u,\phi)=
             \begin{pmatrix}
                0&e\otimes\phi\\
                u\otimes\omega(e,-)&0
             \end{pmatrix},\quad e\in L,\quad (u,\phi)\in M
$$
的线性组合。

这是两个标准模的同型分解与平凡、伴随型的分离。也可对 $L$ 上的 $\operatorname{diag}(1,-1)$ 分权再取上下三角元的括号得到。$U=0$ 时引理已经成立。

设 $\tau=\operatorname{tr}(D)$。由 $[Z_D,X_e]$ 得
$$
  (u,\phi)\in M\ \Longrightarrow\
             ((D+\tau I/2)u,-\phi(D+\tau I/2))\in M .               \tag{1}
$$
故 $M$ 在 $U$ 上的投影稳定于 $\mathfrak r$。将其与 $L$ 直和即得 $\mathfrak l$ 不变子空间，所以投影满。对偶论证同样给另一个投影满。取 $\omega(e,f)=1$，由 $[X_e(u,\phi),X_f(v,\psi)]$ 减掉 $L$ 上无迹块，得
$$
       D=u\otimes\psi+v\otimes\phi\in\mathfrak r
                 \quad((u,\phi),(v,\psi)\in M).                      \tag{2}
$$

## 二　若一个核非零，便有全部非对角块

令 $K=\{u:(u,0)\in M\}$，$K'=\{\phi:(0,\phi)\in M\}$。两个投影满给同构 $U/K\simeq U^\vee/K'$，由 (1) 它交织两侧对应的作用。

若 $u\in K$ 非零，选 $\psi(u)=1$，由 (2) 得 $D=u\otimes\psi$。此时 $D^2=D,\ \tau=1$。第一侧商上的作用为 $I/2$，而第二侧商上的作用只能有 $-1/2,-3/2$ 两种特征值，故商都为零。于是 $M=U\oplus U^\vee$。由 (2) $\mathfrak r=\operatorname{End}(U)$，所以 $\mathfrak l=\mathfrak{sl}(V)$。若 $K'$ 非零，两核维数相同，归入同一情形。

## 三　余下正好是一个交替型

若两核皆零，$M$ 是同构 $u\mapsto B(u,-)$ 的图。固定 $(u,\phi)\in M$，用 (2) 两次取它本身，得 $D=2u\otimes\phi$，$\tau=2\phi(u)$。代入 (1)，得
$$
                           3\phi(u)(u,-\phi)\in M .
$$
所以 $\phi(u)=0$。这对每个 $u$ 成立，$B$ 是完美交替型。

由 (1) 知 $D+\tau I/2$ 保持 $B$，它的迹必为零，即 $(1+\dim U/2)\tau=0$。故 $\mathfrak r\subseteq\mathfrak{sp}(U,B)$。反过来 (2) 给出所有对称平方方向，故等号成立。$X_e(u,B(u,-))$ 恰给 $\omega\oplus B$ 的全部保型非对角方向。因而 $\mathfrak l=\mathfrak{sp}(V,\omega\oplus B)$。证毕。

此处的不可约性是对 Lie 代数的要求。对整个可能不连通的算术群不可约并不自动满足该要求。下一份将用秩一元全部共轭的约化处理这个差别。
