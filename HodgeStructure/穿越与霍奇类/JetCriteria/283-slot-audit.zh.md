# 283　从槽数多项式到固定窗口内一次取回的 Lean 核验

[SlotProof](./SlotProof/AUDIT.txt) 形式化 [281](./281-albanese-leading.zh.md) 和 [282](./282-albanese-inverse.zh.md) 中的代数部分。联合终点为 [Slot.joint](./SlotProof/SlotMain.lean)。这里明确它的输入、输出和未形式化的部分。

## 一　两种多项式矩阵

按 281 式 (1)，除掉 $c^{r-2}$，通过 Poincaré 配对转为线性算子，再限制到 $D_k$。用 $r$ 作为不定元，所得有理多项式矩阵为 $M_k$。这一步使用有序槽交数、极化和 Künneth 展开，均为手证。把公共首系数记为 $a=cC\ne0$，其中 $C$ 为 281 式 (2) 的常数。

* 偶次 $k=2j$，把 $h^j$ 选为指定的基元，其余基元取 $D_k$ 与该页 $K_j$ 的交。指定行次数至多 $q+2$，其对角最高系数 $b$ 满足 $b\,j!(n-j)!=a\,n!$。其余各行次数至多 $q+1$，每个对角的该次系数为 $a$。除指定列外，非对角项的次数严格低于相应行上界。
* 奇次 $k=2j+1$，$0<j<n-1$。按 $h^jH^1$ 与 $K'_j$ 分块。所有行次数至多 $q+1$，非对角项次数更小。各对角项该次系数或为 $a$，或为 $a+b$ 且 $b\,j!(n-1-j)!=-a\,(n-1)!$。

两条正是 [Slot.Even 与 Slot.Odd](./SlotProof/SlotShape.lean) 的假设。零维奇次矩阵也允许。对后一种，内核证明 $1<\binom{n-1}j$，所以两种对角首项均非零。[Slot.wedge](./SlotProof/SlotDegree.lean) 逐置换检查行列式，非恒等置换必有至少一列损失一次，故行列式次数恰等于行上界之和。

[Slot.commonCut](./SlotProof/SlotWindow.lean) 取任意一批这种矩阵，按总阶数预算 $(n+1)2^{2q}$，给出从任一起点开始、跨度 $(q+2)(n+1)2^{2q}$ 的整数区间内同时行列式非零的一枚槽数。证明不需要输入任何数值特征根或多项式分解。

## 二　不同槽数可以有不同的动机

在每个候选次数上，取一个有理代数 $\mathcal E$，例如
$$
          \operatorname{End}(h(X)\oplus h(Y)\oplus N).
$$
低、高投影为 $f,g$，假设 $gf=0$，置 $p=(1-f)(1-g)$。左逆的候选输入是
$$
      T R=p+vu,\qquad up=u,\quad pv=v,
                      \qquad eu=u,\quad ve=v.
$$
$e$ 是误差动机 $N$ 的单位投影。在 282 中把各箭头放入直和大环对应位置，$R$ 为 280 的 $R_0P$，$T$ 为 $PR_0^t$ 除给定标量，$u,v$ 为 282 第三节的因子箭头。终点不要求 $\mathcal E$ 本身有限维。

给出到有限维矩阵代数的实现 $\varphi$，并假设
$$
           \varphi(y)=0\quad\Longrightarrow\quad
                      (e\,y\,e)^m=0\quad\text{对某个 }m .
$$
这是假设在 $N$ 所在位置的幂零性。具体动机中的 Kimura 定理仍是外部引理。若 $1+\varphi(v)\varphi(u)$ 可逆，则 $1+\varphi(u)\varphi(v)$ 可逆。[Slot.capture](./SlotProof/SlotRange.lean) 证明它的左逆可在 $\varphi$ 的像中取到，用的是像空间上的乘法单射即满。把提取的代表 $z$ 改成 $1+e(z-1)e$，误差成为
$$
                    e(1-z(1+uv))e .
$$
因此 [Slot.geometric](./SlotProof/SlotInverse.lean) 通过有限次乘加给出真正的左逆，继而 Slot.transfer 给出 $p+vu$ 在所需部分的左逆。Slot.split 将这段合成。

## 三　接合处

联合定理中 factor 假设为
$$
         \prod_k\det M_k(r)
                    =b_r\det(1+\varphi_r(v_r)\varphi_r(u_r))
$$
对起点以后的每个 $r$ 及某个有理数 $b_r$。这是行列式的数值恒等式。按 281 第四节，$D_k$ 的商上归一化后为恒等算子，故对应的 $b_r$ 就是把同槽的归一化补回各 $D_k$ 的标量行列式之积，即
$$
                 b_r=\left(rV_{r-1}/c^{r-2}\right)^{\sum_k \dim D_k}.
$$

槽数可变，故允许环、矩阵维数、映射及上述核内幂零次数全部变化。Slot.joint 得同一槽数 $r$ 在上述固定跨度内，且在原代数中有一个 $L$ 满足 $L R_r=p_r$。这里的样本形式要求对每个自然数都有定义，低于起点时可用零投影和零箭头填入空样本，factor 仅在起点以上要求。

形式化由这些已列明的代数输入开始。并未在 Lean 重建 $X$、其基本群、商奇点、Chow 理论、Betti 实现或 Kimura 定理，也没有形式化从有序槽几何导出矩阵输入的部分。因此它是这个构造的代数核验，不是一般霍奇猜想的端到端证明。
