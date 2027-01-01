# 典范除子的符号与整表配对，Lean 核验范围

对应 [302](./sum-jacobian-pfaffian.md) 第二、三节。[CanonicalRows](./CanonicalRows/CaExact.lean) 用抽象的分次乘法关系证明**对所有有序位置数**的 Pfaffian 振幅和正交收回。这里只用特征零域 $K$。几何取 $\mathbf Q$。

## 一　模型的输入

设 $A$ 为带单位的结合代数，不要求交换。$D$ 给每个槽 $i$ 一次字母 $a_i(v)$、点字母 $p_i$，及单槽交表 $b(v,w)$。假定不同槽的一次字母反交换、同槽相乘为 $b(v,w)p_i$；点字母与这些字母及彼此交换，和同槽的正次相乘为零。曲线积的上同调满足这些条件。

[Model](./CanonicalRows/CaTop.lean) 记录 $u=g-1$ 与恰 $2u$ 个槽，测试泛函 $L$ 在任何含 $\sum_i a_i(v)$ 因子的乘积上为零，且
$$
                        L\big((\sum_i p_i)^u\big)=(2u)!.
$$
302 对应的 $L$ 是与 $Z_S$ 的积分。第一条件由 Abel 一次在典范线性系上为零，第二条件由典范射影空间上超平面顶幂及有序盖次数得到。这些几何条件是手证输入。计算的单条目是把所有字母送往互异位置的全和，除以 $(2u)!$。这是对称测试上的单条目的值，使用 $Z_S$ 的置换不变性。

## 二　核验的论证

[slots](./CanonicalRows/CaSlots.lean) 递归取互异位置，不预设容斥和式。令 $A(w)=\sum_i a_i(w)$，$P=\sum_i p_i$，$\mathcal S(l)$ 为列表 $l$ 的一次字母的互异位置全和。则 [collision](./CanonicalRows/CaExpand.lean) 按首位展开，给出
$$
 A(w)\mathcal S(l)=\mathcal S(w::l)+
                  P\sum_{j=1}^{|l|}(-1)^{j-1} b(w,l_j)
                                    \mathcal S(l\setminus j).
$$
右边通过逐项递归实现。应用 $L$ 后得逐次配对的负号。再把 $t$ 个点字母和 $t$ 个单位计入，[formula](./CanonicalRows/CaFormula.lean) 得单条目恰为
$$
                   t!(-1)^n\operatorname{Pf}(b(v_i,v_j)),\qquad
                           n+t=u,\quad |l|=2n .
$$
Pfaffian 依首行展开定义。此处一次字母反交换与同槽交表从头到尾只用所列公理，符号和阶乘没有作为假设。

[pf_split](./CanonicalRows/CaSplit.lean)、[pf_scale](./CanonicalRows/CaScale.lean) 给正交分块和每个配对的统一缩放。于是 [transport](./CanonicalRows/CaTransport.lean) 推出 302 式 (3) 的单字等式，前 $2m$ 个一次位置与另一列 $F$ 的像正交，$F$ 将配对放大 $e$。第二张曲线 $u=g-1$，第一张为 $u+m$，在 $t$ 个点的位置也各带 $e$；所有项合起来的幂次固定为 $u$。

## 三　非零检验

[contract](./CanonicalRows/CaSeries.lean) 给任意有限 $K$ 线性组合的同一收回式。[canonical](./CanonicalRows/CaExact.lean) 在前组给出一份标准辛基排列时，输入 $e\ne0$ 及第二组线性组合的值 $(2u)!(-1)^u$，推出整份检验为
$$
                           (-1)^{u+m}e^u(2u)!\ne0 .
$$
后一份输入是 302 第一节法丛陈类手证的自交。辛基可在正交补上由非退化性选取；[Pairs](./CanonicalRows/CaBasis.lean) 仅需每一对内首字配下一字为一，配所有后续字为零。

本包未形式化复曲线、Künneth 定理、Gysin、几何自交、Tate 判据、Kimura 定理与 296–306 的相对范畴。把测试式算到非零后，仍需 [303](./sum-jacobian-point.md) 的几何论证才能得到真实有支撑的循环。
