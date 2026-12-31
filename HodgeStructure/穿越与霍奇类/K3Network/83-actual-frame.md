# 从切向的正交线到双平面上的二十一份实际选层

这里把[对数截面](./81-forty-five.md)与[迷向二平面的切向](./82-legendrian.md)逐项认同，精确到二次型，不仅仅是行列式。几何手证。仍记 $\beta=b_z$，$D=Z(\beta)$，$\alpha\wedge\beta=c$ 切出八次曲线 $C$，$\nu=W(-5)$。在 $C$ 上设 $\sigma=s|_C=t^2s_\Gamma$，$s=A^2\alpha+B\beta$。采用上述一般位置，所有零点的运算可放在同一张仿射图中，或在各点分别取标架。

## 一　比行列式更强的等距

固定底侧二十五维空间
$$
      B_D=H^0(D,\mathcal O_D(1)),\qquad
       (u,v)_D=\operatorname{Tr}_{D}\!\left(\frac{uv}{J_\beta}\right),
        \qquad J_\beta=F\det(d\beta_{\rm ord}).
$$
这里 $J_\beta$ 是[第七十九份](./79-log-sections.md)局部留数中的分母，在 $D$ 取值于 $\mathcal O_D(2)$。在 $B_D$ 内取二平面
$$                    I=\{(Au/t)|_D:\ u\in H^0(C,\nu)\}.
$$
它迷向。令 $N=I^\perp/I$。若简单零点的普通 Jacobian 给定平方根 $\tau_p$，例如取[重复特征值条件](./80-repeated-zeros.md)的 $\operatorname{tr}(dv_s)_p/2$，则有二次空间等距
$$
    \boxed{\left(H^0(\Gamma,\mathcal O_\Gamma(-3)),
             \operatorname{Tr}_{\Gamma}(Fxy)\right)
                                \simeq \left(N,(-,-)_N\right).}          \tag{1}
$$
在给出以上代数数据的任何复扩域上均成立，无需预先给二十一个点排序，亦不需要给它们选层。这里 $\tau$ 取为定义在 $\Gamma$ 上的平方根。

在 $z=1$ 图用坐标 $x,y$，以 $dc\wedge\omega=dx\wedge dy$ 给 $K_C=\mathcal O_C(5)$ 的局部标架。则[第八十二份](./82-legendrian.md)的微分为
$$                         \eta=\frac{\sigma/\beta}{t^2}\omega .
$$
其中 $\sigma/\beta$ 是 $\mathcal O_C(15)$ 的亚纯截面，$\eta$ 的取值线丛为 $K_C\nu^{-2}$，除子为 $\Gamma-D$。取法向 $n$ 与切向 $T$ 使 $dc(n)=1,\ \omega(T)=1$。在 $d\in D$，由 $c=F\det(\alpha,\beta)$ 及 $\beta(d)=0$ 得
$$                  F\det(\alpha,d\beta(n))=1,\qquad
                      d\beta(T)=-J_\beta\alpha .
$$
故 $\eta$ 的留数为 $-A^2/(J_\beta t^2)$。二十五维型就是第八十二份极点配对的负号版本，以 $u\mapsto Au/t$ 表示。特别 $I$ 迷向。

在 $p\in\Gamma$，$F\det(s,\beta)=A^2c$，所以
$$          F\det(ds(n),\beta)=A^2,\qquad
             ds(T)=d_C(\sigma/\beta)(T)\,\beta.
$$
因此 $FJ_{\rm ord}=A^2d_C(\sigma/\beta)(T)$。在 $T$ 对应的局部参数上，$\eta$ 的一阶系数为 $FJ_{\rm ord}/(A^2t^2)$。因先前极点配对已反号，主部在 $N$ 上的配对取这里的正号。将 $\Gamma$ 处的主部系数取为
$$                            (At/\tau)\,x ,
$$
即得到 (1)。确实 $\tau$ 的扭转为 $\mathcal O(13)$，$x$ 取值于 $\mathcal O(-3)$，所得主部取值于 $W(-10)=\nu\otimes T_C$。主部总可提升，选择差恰被 $I$ 商掉。

## 二　切向逐槽恢复层标记

选定 $p$ 在双平面上的一层 $w_p^2=F(p)$ 后，取 $x=1/w_p$ 在该槽而其余为零，得到 $N$ 上对应的一枚单位向量 $n_p$。两层恰是该线上的两枚单位向量。此线正是第八十二份切空间的一条秩一方向的像线。于是有序二十一份选层给出了 $N$ 的一组标准正交基。换层与置换在这组基上就是实际的反号与置换。

由 $B_D$ 的配对，$\det N$ 与 $\det B_D$ 规范相联，因滤过的另外两块为 $I$ 及 $I^\vee$。$B_D$ 的取向变动恰是 $\Delta(F)$ 的平方根字符，由第七十九份用于 $\beta$ 即得。还可在二次型层面核对。在 $B_D$ 内，线性式的三维求值空间为迷向，正交补模去它是第七十九份的 $M$，至多差通用符号。故由 Witt 消去，
$$                        N\simeq \mathbb H\perp M ,
$$
$\mathbb H$ 为一个双曲平面。这里以 $\mathbb C$ 为常数，负一为平方。这一等距不必选定，更没有把 $M$ 当作带有有理 Betti 标记的固定代数循环。

## 三　必须保留哪一份选择

式 (1) 使一处 $\tau_p$ 反号就等于对应单位向量反号。若把法向迹的全部选择等重合起来，这二十一张正交线仍在，但取向信息已经消失。更具体地，固定其余辅助数据，第八十一份给定 $\tau_p$ 后可行的 $H$ 是同一仿射线性空间的一次平移再去坏闭集。只用一般线性条件将 $H$ 切到有限时，每一批迹的选择恰有一个解，所有有限批都可同时避开坏闭集。所得带号读数逐点抵消。

因此本构造中有两个性质不同的步骤。第一步已把极一般双平面的真实点对、完全正交的单位标架、接触切空间的秩一方向放在同一批代数数据里。第二步要在循环推前时选出取向不相消的一组。独立作一般线性切片仍缺这一步。
