# 保持一份实际椭圆映射不动，在其正交补中找两张整双曲平面

按[第 204 份](./204-exact-denominator.zh.md)固定 $K=\mathbb Q(\zeta_3)$，$\mathcal O=\mathbb Z[\zeta_3]$，$\Lambda=H^1(Y,\mathbb Z)$。取曲线族局部平坦标记，在一次格上以 $\zeta=\zeta_3$ 表示换层拉回。对固定的 $H^1(E_3,\mathbb Z)$ 生成元 $u$，取
$$
           \epsilon=\int_{E_3}u\cup\zeta u=\pm1,\qquad
           E(v,w)=\epsilon^{-1}\int_Y v\cup w.
$$
定义第二变量线性的 Hermitian 型
$$
              H(v,w)=E(v,\zeta w)+(1+\zeta)E(v,w).
$$
它为 $\mathcal O$ 上幺模型。由 $\zeta^2+\zeta+1=0$ 及交配对不变，直接得到 $H(v,\zeta w)=\zeta H(v,w)$ 和 $H(w,v)=\overline{H(v,w)}$。若 $v\in\Lambda\otimes\mathbb Q$ 对全格的 $H$ 值都在 $\mathcal O$ 中，则取 $\zeta$ 的系数得 $E(v,\Lambda)\subseteq\mathbb Z$，故 $v\in\Lambda$。这是幺模性。

记 $Q(v)=H(v,v)=E(v,\zeta v)$。一份实际等变态射 $f$ 的向量 $v=f^*u$ 满足
$$
                             Q(v)=\deg f .
$$
在 $V=\Lambda\otimes_{\mathcal O}\mathbb C$ 上，该型的符号为 $(2e-1,e-1)$，全纯子丛 $A$ 正定。确实交配对与换层实作用在共轭角色上相伴，$Q$ 对指定特征部分的实向量原像正比于一次极化的带号 Hermitian 型，符号由椭圆曲线的生成元校准。也可把实向量写为 $z+\bar z$，此时 $Q$ 为 $\epsilon^{-1}(\bar\zeta-\zeta)\int_Y z\cup\bar z$，得同一结论。

## 1. 双曲平面引理

任取整本原向量 $v$，$d_0=Q(v)>0$。当 $e\ge4$，存在整正交分解
$$
           \Lambda=\Lambda_0\perp(\mathcal O z\oplus\mathcal O w)
                                \perp(\mathcal O z'\oplus\mathcal O w'),
                  \qquad v\in\Lambda_0,
$$
每张平面的矩阵均为 $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$，且 $H(v,\Lambda_0)=\mathcal O$。

先在 $K$ 上取 $v$ 的正交补。其符号 $(2e-2,e-1)$ 两边均至少三。按 [Meyer 定理，亦见 Peters 讲义定理 3.3.2](https://www-fourier.univ-grenoble-alpes.fr/~peters/Books/QuadraticForms/QuadForms.pdf#page=84)，不定非退化有理二次型在秩至少五时有非零有理零向量。将每份 Hermitian 型忘为有理二次型，其秩是 $K$ 维数的两倍。由此在 $K$ 上找出第一枚各向同性向量，再配双曲平面后取正交补。重复三次，到第三次使用时最小 $K$ 维数仍为五且仍不定。因此在 $v^\perp$ 中有一份三维全各向同性 $K$ 子空间。

与整格交得饱和子模 $I$，因 $\mathcal O$ 是主理想整环，$I$ 自由且是模直和项。取基 $z_1,z_2,z_3$，用幺模性取 $H(z_i,w_j)=\delta_{ij}$ 的整向量。将 $w$ 列加上 $z$ 列乘一份整矩阵 $C$，其 Gram 矩阵改变 $C+C^*$。任意整 Hermitian 矩阵均可如此给出，因为非对角只填一半，对角用 $\operatorname{Tr}_{K/\mathbb Q}\mathcal O=\mathbb Z$。故可令全部 $H(w_i,w_j)=0$，取得三张幺模整双曲平面，按幺模性从原格正交分离。

$v$ 在这三张平面上的分量只有 $z_i$ 坐标。对 $I$ 换整基，并对 $w_i$ 作逆共轭转置变换，可令这份分量只占第一张。余下两张即所求。把第一张与原正交补合并得 $\Lambda_0$。由于 $v$ 在该幺模格中仍本原，$H(v,\Lambda_0)=\mathcal O$。

## 2. 小向量调节任意整值

对每个 $\delta\in\mathbb Z$，在一张整双曲平面有 $u_\delta$ 满足
$$
                Q(u_\delta)=\delta,\qquad
                \|u_\delta\|\le C\sqrt{1+|\delta|}.
$$
范数指任一固定的正定 Euclid 范数。取 $k=\lfloor\sqrt{|\delta|}\rfloor$，令 $x=(2k+1)+k\zeta,\ y=l+s\zeta$。则
$$
               Q(xz+yw)=2\operatorname{Re}(\bar x y)=(3k+2)l-s .
$$
取 $l$ 为最接近 $\delta/(3k+2)$ 的整数，$s=(3k+2)l-\delta$，即得所需估计。第二张平面只用来添一个独立坐标一，保证最后向量一定是本原的。
