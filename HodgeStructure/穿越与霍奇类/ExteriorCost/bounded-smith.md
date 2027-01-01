# 在同一个给定丛弧上，不枚举自同态便能求出每一档的完整读数空间

沿[有界丛族](./bounded-contact.md)的框架，但此处可逐一固定一份任意的 $X_m$ 丛 $P$。框架只需对这一份丛足够高。取 $R$ 一张仿射图，$E=\operatorname{End}(W)$ 为框架矩阵空间，$q=\dim E$。写 $H$ 为此前的复代数商空间，也可取第 5 节的有限代数表商。

## 1　只需一张线性条件表、若干行读数

矩阵保持核的条件为 $M(x)c=0$，$c\in E$，$M$ 的条目在底图上正则；固定 $P$ 及其框架后 $x$ 是一条 $\mathbb C[t]/t^m$ 值弧。对任意 $\lambda\in H^\vee$，取一行正则函数 $\ell_\lambda(x)$ 使
$$
              \lambda\bar C(P,N)=\ell_\lambda(x)c .
$$
的确普遍函数在 $c$ 上齐次一次，因自同态整体乘数即按同一标量缩放插入迹。关联环按矩阵次数分次，次数一的元素正好由线性行给出，换代表只差条件行的线性组合。这在非约化底上也成立。

设 $B$ 为任意 $q$ 列的厚层矩阵。将其任意提到 $\mathcal O=\mathbb C[[t]]$，记其各阶子式理想为 $I_k$，$I_0=(1)$。置
$$
            L_m(B)=\min_{0\le k\le q}
               \big\{(q-k)m+\operatorname{ord}_t I_k\big\}.
$$
缺阶或全零子式的阶为无穷。这个数与提升无关，因为它正是 $B$ 的行与 $t^m\mathcal O^q$ 共同生成的子模的余长。用 Smith 形即可看出，或直接在加上 $t^m I_q$ 后的矩阵上取所有最大子式。

## 2　精确公式

令 $L$ 是 $M(x)$ 的行加 $t^m\mathcal O^q$ 生成的模。则对所有允许自同态，$\lambda\bar C(P,N)$ 的最低可见阶（全零记 $m$）是
$$
 \boxed{\quad
      \sigma_\lambda=m-L_m(M(x))
                +L_m\begin{pmatrix}M(x)\\\ell_\lambda(x)\end{pmatrix}.
               \quad}                                            \tag{1}
$$
确实，令 $F=\mathcal O^q/L$。待求列 $c$ 正好对应
$\operatorname{Hom}_{\mathcal O}(F,\mathcal O/t^m)$。行 $\ell_\lambda$ 给出的元素 $y\in F$，其生成的循环子模长度为
$$
             e=L_m(M(x))-
                  L_m\begin{pmatrix}M(x)\\\ell_\lambda(x)\end{pmatrix}.
$$
于是 $t^e y=0$，故任何值都至少含 $t^{m-e}$。在 $F$ 的 Smith 直和中取 $y$ 消灭指数最高的一项 $\mathcal O/t^b$，用乘 $t^{m-b}$ 把它嵌入目标，便达到这个最高可见长度。再用标量乘任意多项式，得到恰为 $t^{m-e}(\mathcal O/t^m)$ 的整份标量理想。

特别对于 $0<j<m$，固定 $P$ 不改，**单个**幂零自同态在第 $j$ 项给出的实际方向集合就是线性空间
$$
                  \{\lambda:\ \sigma_\lambda>j\}^{\perp}.
$$
先不要求幂零时，值集是线性空间，能在不晚于第 $j$ 项读到，就能乘一个 $t$ 幂恰在第 $j$ 项读到。最后按[有界丛族第二节](./bounded-contact.md)扣常数特征值，正次读数保持，所以无需用多个幂零丛的直和才能实现此等式。不预先知道全部代数类时，可先投到有限表的商，或直接对 $H^p(X,\Omega_X^p)$ 的各行算 (1)。后一做法对任意自同态的零次项也成立，改为幂零时只保留正次项。
