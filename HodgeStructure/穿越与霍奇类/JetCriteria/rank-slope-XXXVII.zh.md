# 幂零锥喷射上轨道一形式的精确阈值　充分性

**工作手证，纯矩阵方法。** 取 $n\ge2,\ \ell\ge2$。记
$$
     J_\ell=\{L(\tau)=A+\tau L_1+\cdots+\tau^{\ell-1}L_{\ell-1}:
                \det(x-L(\tau))=x^n\bmod\tau^\ell\}.
$$
这是以厚度而非最高阶编号的通常幂零锥喷射。由 [Eisenbud–Frenkel，Mustaţă 附录定理 A.2](https://arxiv.org/pdf/math/0008002#page=27)，它既约、约化且为完全交。矩阵情形使用 $\mathfrak{sl}_n$，因迹条件已逐项强迫无迹。常值系数 $A$ 正则幂零即只有一条 Jordan 链的开部稠密且光滑。

在这个开部写
$$
                L_1=[D,A],\qquad
                \mu_i(L)=\operatorname{tr}(A^iD),\quad1\le i<n .
                                                                    \tag{1}
$$
可取循环向量 $b$，用 $b,Lb,\ldots,L^{n-1}b$ 作局部基，$D$ 取这份基矩阵的一次导数乘常值逆。因所有与 $A$ 交换的矩阵都是 $A$ 的多项式，(1) 不依赖 $D$，并在该开部正则。$i=1$ 这份是正则幂零轨道上常用的 Liouville 一形式作用在首切向的值，整体号随交换子约定。

**定理。** $\mu_i$ 延为 $J_\ell^{\rm sn}$ 的全局正则函数，当且仅当
$$
                       \boxed{\ i\ell>n.\ }                         \tag{2}
$$

这里 $\mathrm{sn}$ 表半正规化。即使 (2) 成立，它也从不延为 $J_\ell$ 本身的正则函数。以下证充分性，必要性及各阶的完整线性组合放在下一页。这个结果不需要任何关于霍奇类的外部输入。

## 一　把足够高的阶数换成一张稳定格

记 $O=\mathbb C[[\tau]]$，$K=\mathbb C((\tau))$，$V=O^n$，并取 $L$ 的标准多项式代表 $\widehat L$。置
$$
                     M=\tau^{-1}\widehat L^i,\qquad
                     \partial=\tau\,d/d\tau .
$$
由 Cayley–Hamilton，$\widehat L^n\in\tau^\ell M_n(O)$。于是
$$
                      M^n\in\tau^{i\ell-n}M_n(O)\subset\tau M_n(O).
                                                                    \tag{3}
$$
实际只假设 $L^n=0\bmod\tau^\ell$ 也有 (3)。取任一 $O$ 格
$$
            V\subseteq \Lambda\subseteq\tau^{1-n}V,\qquad
                          M\Lambda\subseteq\Lambda .                 \tag{4}
$$
这样的格总存在，$\sum_{a=0}^{n-1}M^aV$ 即满足 (4)，且在这份格上 $M^n\Lambda\subset\tau\Lambda$。所以 $M$ 的特征多项式模 $\tau$ 为 $x^n$，因而在任一稳定格上约化都是幂零。未要求 $M$ 本身已在标准格上整。

对格基矩阵 $Y\in\mathrm{GL}_n(K)$，$\Lambda=YV$，计算
$$
                 F(M,Y)=[\tau^0]\operatorname{tr}
                                     \big(M(\partial Y)Y^{-1}\big).  \tag{5}
$$

## 二　所有格的答案相同

同格换基 $Y\mapsto YP$，$P\in\mathrm{GL}_n(O)$，差项取自
$\operatorname{tr}(Y^{-1}MY\cdot(\partial P)P^{-1})$。第一因子整，第二因子被 $\tau$ 整除，故常数项为零。

对两张格应用初等因子标准形。分别作同格换基后，可设第二份基为
$$
              Y'=Y\operatorname{diag}(\tau^{a_1},\ldots,\tau^{a_n}),
                    \qquad a_1\le\cdots\le a_n.
$$
置 $M_1=Y^{-1}MY$，$M_0=M_1\bmod\tau$。第二份格稳定，故
$\tau^{a_j-a_i}(M_1)_{ij}$ 整。于是当 $a_i>a_j$ 时 $(M_0)_{ij}=0$。$M_0$ 对等指数分块上三角，又由 (3) 幂零，所以每个对角块都幂零。故
$$
           F(M,Y')-F(M,Y)
               =\sum_i a_i (M_0)_{ii}=0 .                          \tag{6}
$$
此处一定要按相同初等因子分组，单个对角元未必为零。实质上不要求格在 (4) 的界内，界只用来保证存在一个有限维参数空间。

## 三　由射影的所有选择降到半正规化

(4) 的关联空间在 $J_\ell$ 上射影。具体在有限多个 Grassmann 簇中取 $\Lambda/V\subset\tau^{1-n}V/V$。要求它稳定于 $\tau$，并要求 $M$ 把 $\Lambda/\tau V\subset \tau^{1-n}V/\tau V$ 送进 $\Lambda/V\subset\tau^{-n}V/V$。因为 $M(\tau V)\subset V$，这些都是实际线性关联的闭条件。取其约化概形 $\mathscr G$。

(5) 在 $\mathscr G$ 上确为正则函数。分开每个固定长度 $b=\dim_\mathbb C(\Lambda/V)$。在 $\Lambda/\tau V$ 里除去 $\tau\Lambda/\tau V$，所得为秩 $n$ 的丛，因为后者正是 $\Lambda/V$ 乘 $\tau$ 的同构像。逐开片选基并提升到 $\tau^{1-n}V/\tau V$，取其有限 Laurent 代表，逐点由 Nakayama 得格基 $Y$。$\det Y$ 的最低指数恒为 $-b$，对应系数逐点不零。更低各项在约化底上恒零。故计算 (5) 所需的 $Y^{-1}$ 有限多项都为所在开片的正则函数。由同格独立性粘合即得。

在 $J_\ell\times\mathbf A^1$ 中取 $\mathscr G$ 依 (5) 的图像并赋约化结构。因为 $\mathscr G\to J_\ell$ 适当，该像闭且到 $J_\ell$ 适当。也可先在 $\mathbf P^1$ 中取像，因没有无穷点仍落在仿射图。每个几何纤维恰一个点，由 (4) 的存在和 (6) 的唯一性。故为有限普遍双射，在特征零下剩余域不变。因此该图是次整扩张，坐标函数沿半正规化成为正则函数。

## 四　它就是所需的首切向读数

回到 $A$ 正则的开部，取循环向量基
$P(\tau)=(b,\widehat Lb,\ldots,\widehat L^{n-1}b)$，则 $P$ 整可逆，
$$
             P^{-1}\widehat L P=J+\tau^\ell R,\qquad R\in M_n(O),
$$
$J$ 是标准前移。取 $a_k=\lfloor k/i\rfloor$，$0\le k\le n-1$，并取 $Y=P\operatorname{diag}(\tau^{-a_k})$。$J^i$ 将每个未消失槽的权提高一，故除以 $\tau$ 后保持此格。误差项本来被 $\tau^{\ell-1}$ 整除，经对角换基后最多损失 $\lfloor(n-1)/i\rfloor\le\ell-1$，仍整。于是此 $Y$ 可代入 (5)。

$P$ 对 (5) 的贡献为 $\operatorname{tr}(A^i P'(0)P(0)^{-1})=\mu_i$。对角幂的贡献取自
$$
   -\tau^{-1}\operatorname{tr}
       \left((J+\tau^\ell R)^i\operatorname{diag}(a_k)\right),
$$
因 $J^i$ 对角为零且 $\ell\ge2$，常数项为零。故 (5) 延拓了 (1)。这也证明在通常幂零锥喷射上答案不依赖 $\widehat L$ 的所选更高项，只需对任一代数族的提升先在稠密开部计算。
