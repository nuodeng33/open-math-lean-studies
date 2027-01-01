# 348　带一枚伪反射的不可约单值，直接确定连通李代数

这是 [347](./347-all-root-models.zh.md) 处理一般不对称字符需要的线性代数。结论与经典超几何单值分类在此范围吻合。以下证明只用线性代数群的基本表示论，不引用完整分类。

设复向量空间 $V$ 维数 $s\ge4$，$G\subset\mathrm{GL}(V)$ 为代数群，满足：

1. 在 $V$ 上不可约，且有一个正则幺幂元，Jordan 形为单个 $J_s(1)$；
2. 行列式像有限，且有一枚伪反射 $R$，即 $\operatorname{rk}(R-1)=1$。

记 $\lambda=\det R$，$\mathfrak g=\operatorname{Lie}G$。则 $\mathfrak g$ 只能是 $\mathfrak{sl}(V)$ 或保持某非退化型的全李代数。后者只能在 $\lambda=-1$ 时为正交，$\lambda=1$ 时为辛。特征型若存在只差标量。由 332 第一节同理，幺幂根平凡，故单位分支约化。其包含单个大 Jordan 块，所以作用不可约。又 $\mathfrak g\subset\mathfrak{sl}(V)$。

## 一　$\lambda\ne\pm1$

写 $V=E\oplus W$，$E$ 为 $R$ 的 $\lambda$ 特征线。伴随 $R$ 有 $1,\lambda,\lambda^{-1}$ 三个不同权，故 $\mathfrak g$ 中每个算子的两个非对角块都可以分别取出。$W$ 中由所有 $E\to W$ 块张成的像受对角块保持，故它与 $E$ 的直和由全李代数保持，必为整个 $V$。对偶同理。于是两种非对角块都完整，括号给出全无迹李代数。

## 二　按一维和二维共同处理其余两种情形

若 $\lambda=-1$，仍以 $E$ 记负线，取其上一个非退化对称型 $b$，$W$ 为正空间。此时记 $l=1,\epsilon=1$。

若 $\lambda=1$，写 $R=1+u\phi$，$\phi(u)=0$，故 $u\phi\in\mathfrak g$。可选单位分支中的 $g$ 满足
$$
                        \phi(gu)\ne0,\qquad \phi(g^{-1}u)\ne0.
$$
确实两条件由不可约性各给一个非空开部。令
$$
        E=\langle u,gu\rangle,\qquad W=\ker\phi\cap\ker(\phi g^{-1}).
$$
两份共轭幺幂的无穷小算子在 $W$ 上为零，在 $E$ 上给两个相反的根方向，故李代数包含 $\mathfrak{sl}(E)$，群包含对应 $\mathrm{SL}(E)$。在 $E$ 上取非退化交替型 $b$。此时记 $l=2,\epsilon=-1$。

两种情形都由对角元 $(-1_E,1_W)$ 的共轭分出对角块和非对角块。$\mathfrak g$ 的非对角部分必形如由下列算子张成：
$$
       X(a;v,\psi)=
          \begin{pmatrix}0&a\otimes\psi\\v\otimes b(a,-)&0\end{pmatrix},
       \qquad a\in E,\quad(v,\psi)\in K\subset W\oplus W^\vee .
$$
当 $l=2$，这是因为两边都是标准 $\mathrm{SL}(E)$ 表示的多份复制。$K$ 向 $W$ 和 $W^\vee$ 都满射，按第一节的像空间论证即可。

## 三　若有一枚单向块

设 $(v,0)\in K,\ v\ne0$。对任意 $\psi$，选 $(w,\psi)\in K$，取 $b(a,c)=1$，作 $[X(a;v,0),X(c;w,\psi)]$。在 $W$ 上是 $v\otimes\psi$。在 $E$ 上去掉无迹部分后为 $-\psi(v)I_E/l$。所以这份对角元也在 $\mathfrak g$ 中。

对任意 $(u,\phi)\in K$ 用该对角元作括号，得到
$$
 \left(v\psi(u)+\frac{\psi(v)}l u,\
                   -\phi(v)\psi-\frac{\psi(v)}l\phi\right)\in K .
$$
扣去 $(v,0)$ 及 $(u,\phi)$ 的适当倍数，得到
$$
                   \left(0,\ \phi(v)\psi+\frac{2\psi(v)}l\phi\right)\in K .
$$
固定 $\psi(v)\ne0$，右项对 $\phi$ 可逆。故 $K=W\oplus W^\vee$。若最初只有另一方向的单向块，用对偶即可。以上情形都给全无迹李代数。

## 四　若两向成图

此时 $K$ 是非退化线性映射 $h:W\to W^\vee$ 的图。对任意对角元，去掉 $E$ 上的无迹部分后记为 $(t I_E,A)$。由图在其括号下稳定，
$$
               h(Au)+h(u)A=2t\,h(u).
$$
取迹得 $\operatorname{tr}A=t\dim W$，又总迹为零，故 $t=0$，$A$ 保持 $h$。

令 $b(a,c)=1$，取 $[X(a;v,h(v)),X(c;w,h(w))]$ 的 $W$ 对角块。它是
$$
                  v\otimes h(w)-\epsilon w\otimes h(v).
$$
迹必须为零，故 $h(w)(v)=\epsilon h(v)(w)$。于是 $b\perp(-\epsilon h)$ 是全李代数保持的非退化型。上面的对角块已张满 $W$ 上相应的保型李代数；$E$ 上的保型李代数和全部保型非对角块也已经得到。因此 $\mathfrak g$ 恰为全保型李代数。型的唯一性由不可约性和 Schur 引理即得。

上述推导也说明在保型情形全群按相似变化作用，因为全群正规化连通分支。特别若 $G$ 由一枚正则幺幂元和 $R$ 生成的子群取闭包得到，则它实际保型。幺幂元在标量线上必作用平凡；$R$ 为幺幂元时相同，$R$ 为反射时其正空间维数大于半维，限制型不恒零，亦迫相似比为一。
