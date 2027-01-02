# 移动曲线八　去标量后的联络极限与非全纯项的尺度

继续[第七份](./moving-curve-VII.zh.md)。令 $Q$ 带其商内积与标准 Chern 联络。对早已固定的 Grassmannian 开部 $U$，任一 $\phi_k$ 有拉回联络。记
$$
                  D_k=\nabla^V\otimes 1+1\otimes\nabla^{L^k}.
$$
通过 (5) 的光滑商识别把拉回联络写为 $D_k+B_k$。以下 $B_k^\circ=B_k-r^{-1}\operatorname{tr}(B_k)\,\mathrm{Id}$。它是固定丛 $\operatorname{End}_0(V)$ 上的值，不随改变标量联络而变。

**工作手证。** 第七份的构造同时给出
$$
   \|B_k^\circ\|_{C^0}=O(k^{-1/2}),\qquad
   \|\nabla B_k^\circ\|_{C^0}=O(1).                                      \tag{1}
$$
诱导在 $\operatorname{End}(V)$ 上的联络因此一致收敛到由 $\nabla^V$ 诱导的光滑联络，去标量曲率有一致界。这里的 $C^0$ 在原固定光滑标架计算，联络差的导数也用固定背景。商识别不要求为等距，但它和逆都一致有界。

## 一　二次小量

记 $D=A A^\dagger$，伴随在上述固定内积和张幂度量中取。则
$$
   D=\rho\,\mathrm{Id}+R,\qquad
   (D_k A)A^\dagger=\lambda\,\mathrm{Id}+S,\qquad
                     \lambda=\sum_a(\nabla u_a)\overline{u_a}.
$$
这里 $\lambda$ 为复值一形式。下列估计均逐点一致。

$$
 \begin{array}{ll}
       R=O(k^{-1}),       &\nabla R=O(k^{-1/2}),\\
       S=O(k^{-1/2}),    &\nabla S=O(1),\\
       \nabla\rho=O(\sqrt k),\quad \lambda=O(\sqrt k),
                        &\nabla\lambda=O(k).
 \end{array}                                                        \tag{2}
$$
为核前两行，取同一颜色的 $y,z$，令 $\delta=d(x,y)+d(x,z)$。有
$$
       \Pi_x\Pi_y\Pi_z\Pi_x-\Pi_x=O(\delta^2).
$$
单处差项用 $\Pi_x(\Pi_y-\Pi_x)\Pi_x=-\Pi_x(\Pi_y-\Pi_x)^2\Pi_x$，两处差项直接估计。原式对 $x$ 的导数为 $O(\delta)$，可直接对这个平方展开求导。另有
$$
       \Pi_x(d\Pi_x)\Pi_y\Pi_z\Pi_x=O(\delta),
$$
其导数有界。在 $\operatorname{End}(V)$ 中取导数时还可在两端投回，不增阶数。第一式分别乘 $s_{y,k}\overline{s_{z,k}}$、$(\nabla s_{y,k})\overline{s_{z,k}}$，第二式只乘前者。对这些积及其一阶导数逐一用第七份 (4)，得到 $R,\nabla R,S,\nabla S$ 四个界。末行直接由同一份求和式得到。即使不同峰值截面的相位不同，该证明也只用绝对值估计。

## 二　商联络

对任一靶截面 $v$，其正交提升是 $A^\dagger D^{-1}v$。背景中求导再施 $A$，即得
$$
                      B_k=-(D_k A)A^\dagger D^{-1}.
$$
此为商联络，因为 Grassmannian 商丛的 Chern 联络正由平凡丛正交提升、求导后取商给出。$D$ 的上下正界由第七份给出。故
$$
       D^{-1}=\rho^{-1}\mathrm{Id}+O(k^{-1}),\qquad
       \nabla(D^{-1}-\rho^{-1}\mathrm{Id})=O(k^{-1/2}),
$$
直接对 $-\rho^{-1}R D^{-1}$ 求导即可。因此 $B_k+\lambda\rho^{-1}\mathrm{Id}$ 及其导数满足 (1) 的两项估计。所有标量项在取无迹部时消去。

## 三　取得更小阶会强迫什么

任取一批商映射及一致有界的双向光滑识别，如第七份 (1)。这一步只要求 $B_k^\circ$ 一致趋到一份光滑极限 $B^\circ$，可不为零。若
$$
                 \|d\phi_k\|_\infty
                      \,\|\bar\partial\phi_k\|_\infty\longrightarrow0,   \tag{3}
$$
并且 $c_1(V)$ 是霍奇类，则 $V$ 有全纯向量丛结构。

确实 $Q$ 的曲率是固定紧空间 $G$ 上有界的 $(1,1)$ 形式，故拉回后的 $(0,2)$ 项在无迹部仍为 $O(\|d\phi_k\|_\infty\|\bar\partial\phi_k\|_\infty)$，因两输入都是 $(0,1)$ 时必须至少一次进入反全纯导数。双向识别的一致界在此使用。

另一方面，拉回曲率的无迹部为
$$
     \left(F_{\nabla^V}+d_{\nabla^V}B_k^\circ+
                                  B_k^\circ\wedge B_k^\circ\right)^\circ.
$$
所有标量一形式的交叉楔积相消，张幂中的 $k$ 也消去。故无迹曲率以分布意义趋到 $F_{\nabla^V+B^\circ}^\circ$，完全不必先假设曲率本身强收敛。由 (3) 该光滑极限没有 $(0,2)$ 项。由行列式的一次陈类及 Lefschetz $(1,1)$ 定理，可在同一拓扑行列式上选全纯线丛和 Chern 联络。把 $\nabla^V+B^\circ$ 的迹调成这枚联络，只须加一份标量一形式，即行列式联络差除以 $r$。此后整个 $(0,2)$ 曲率为零。由可积 $(0,1)$ 联络给全纯丛，射影情形再由 GAGA 代数化。

特别，若 $F_{\nabla^V}^{\circ,0,2}\ne0$，第一节的族必有
$$
                  \liminf_{k\to\infty}
                          \sqrt k\,\|\bar\partial\phi_k\|_\infty>0,
$$
否则取子列即与极限曲率矛盾。这是固定所给极限联络的结论，不是说任一类都不能更换联络。若第六份 $\alpha$ 真的没有代数代表，则第三节表明**所有**符合收敛条件且携带该标记的选择都不能进入 (3)。
