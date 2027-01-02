# 二次切面整分拆一　正则公共零点与解消后的独立项

沿主册 1759–1770，取分裂二次空间 $(V,q)$ 维 $2r+2$，$r\ge1$，$B$ 为相应双线性型，$Q\subset\mathbf P(V)$ 为光滑偶维二次面。取光滑连通复射影簇 $X$、线丛 $L$ 及截面 $v\in H^0(X,L\otimes V)$。设
$$
 Z=Z(v),\qquad \Delta=\{q(v)=0\},\qquad
             D=\{(x,y)\in X\times Q:B(v(x),y)=0\}.
$$
以下要求 $Z$ 非空、光滑且余维为 $2r+2$，$\Delta-Z$ 光滑。无公共零点时已有主册 1766。本组给**整 Chow 动机**上的分拆。动机记号用同调维数移位，即 $h(Y)(i)$ 在 $\mathrm{CH}_k$ 测试中给 $\mathrm{CH}_{k-i}(Y)$。

**结论。** 置 $\widetilde\Delta=\operatorname{Bl}_Z\Delta$。在它的动机中直接用例外上的超面与一族极大平面给出一个整幂等投影，记像的正交补为 $P_\Delta$。则
$$
 \begin{aligned}
 h(\widetilde\Delta)&\simeq P_\Delta
                     \oplus\bigoplus_{j=1}^{2r}h(Z)(j),\\
 h(D)&\simeq \left(\bigoplus_{i=0}^{2r-1}h(X)(i)\right)
                                    \oplus P_\Delta(r).               \tag{1}
 \end{aligned}
$$
这里的正交是相对转置配对。后文用整数余项消元证明，未从两个形式直和同构直接约掉同一动机。随意再乘一张光滑射影簇作 Chow 测试时，以下操作全部与额外乘积相容。

## 一　同一份方向解消

取 $\widetilde X=\operatorname{Bl}_Z X$，例外 $E=Z\times\mathbf P(V)$。因 $N_{Z/X}=L|_Z\otimes V$，在 $E$ 上 $c_1(\mathcal O_E(E))=\ell-H$，其中 $\ell=c_1(L|_Z)$、$H$ 是 $\mathbf P(V)$ 上超面。新向量截面取拉回后除一次例外方程，线丛为拉回 $L$ 减例外。新向量处处非零，其方向映射在 $E$ 上就是第二投影。

用 $Q_v$ 表方向坐标中的 $Q$、$Q_y$ 表原切面的 $Q$。在 $\widetilde X$ 上作新判别式、切面得到
$$
       \widetilde\Delta=\operatorname{Bl}_Z\Delta,\qquad
                 \widetilde D=\operatorname{Bl}_{Z\times Q_y}D.
$$
两者的例外分别为
$$
     F=Z\times Q_v,\qquad
     J=Z\times M,\qquad
     M=\{(a,y)\in\mathbf P(V)\times Q_y:B(a,y)=0\}.
$$
在 $Z$ 附近平凡化 $L$，各坐标分量为部分正则参数，故可用平展坐标核对。$\Delta$ 是二次锥乘光滑参数，$D$ 是 $Q_y$ 上向量丛 $y^\perp$ 乘光滑参数；两者分别按顶点与零截面吹起，恰是上式。于是 $D,\widetilde D,\widetilde\Delta$ 均光滑。
在 $Z$ 外用 $\Delta-Z$ 光滑及主册 1766 末段。$F$ 在 $\widetilde\Delta$ 内的法线仍有第一陈类 $\ell-H$，$J$ 在 $\widetilde D$ 中同理。

## 二　例外里刚好删去哪些项

在任一 $Q$ 上用 $h$ 表超面、$\lambda_\pm$ 表两族极大平面，$\eta=\lambda_+-\lambda_-$，记
$$
       a_i=
       \begin{cases}
          h^i,&0\le i<r,\\
          \lambda_+ h^{i-r},&r\le i\le 2r-1.
       \end{cases}
$$
给 $Q_v$ 用 $h=H|_{Q_v}$。则 $\{a_i\}_{0\le i<2r}$ 加 $\eta$ 和点类 $o$ 是整基；同时 $\{ha_i\}$ 加 $1$ 和任意一族 $\lambda_\pm$ 也是整基。两件事都用到 $h^r=\lambda_++\lambda_-$，$h^r\lambda_+=o$。特意不把中次的两基向量取成 $h^r,\eta$，那样会有一份指数二。

记 $j:F\hookrightarrow\widetilde\Delta$，$p:F\to Z$。取算子
$$
 U_i(z)=j_*(a_i p^* z),\qquad
                R_i(x)=-p_*(a_{2r-1-i}j^*x)
               \qquad(0\le i\le 2r-1).
$$
$U_i$ 在同调维数的移位为 $2r-i$。用例外自交公式得
$$
             R_i U_k(z)=
                 \delta_{ik}z-\ell\,z
                         \int_Q a_{2r-1-i}a_k .                       \tag{2}
$$
积分在非顶次按零，故修正只可能在 $k=i+1$。合并为 $U,R$ 后，$RU$ 整可逆。于是
$$
            P_\Delta=\operatorname{im}\big(1-U(RU)^{-1}R\big)
$$
在所有乘积检验中正给 $\ker R$。$R$ 是 $U$ 的负转置再将分量倒排，所以 $U(RU)^{-1}R$ 自伴。这就给出 (1) 第一行。

下一份需要跟踪另两枚输入。记 $U_\gamma(z)=j_*(\gamma p^*z)$。若 $\gamma=\eta$ 或 $o$，则 $h\gamma=0$，故
$$
                 R_i U_\gamma(z)=
                       -\ell\,z\int_Q a_{2r-1-i}\gamma .              \tag{3}
$$
这里真正需要的是每一项都含 $\ell$。单取另一族平面代替差时会有未乘 $\ell$ 的中次项。
