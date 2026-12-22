# 第十章显式例的第五门和第六门排除

接续 `PENCIL_SELECTION.zh.md`，增加 20 个证明模块。依据 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree/ONE-DIRECTION-SHARED.md` §§1–4 与 `THREE-SHARED.md` §§1–3、5。目标为后一文件的显式实数例
$$
 L=X^4,\quad H=X^8+X^6+X^3,\quad T=HL,\quad R=H+X^2+X,
 \quad A=T^2-R^2/4,\quad G=TR+LX^2 .
$$
记 $V=\langle1,X,X^2,L,H,T\rangle,\ W=V+\langle A,G\rangle$。实际对象导自 `StructureCompetition.ThreeShared.Flag`。

**本批核心结论**　设任意变化的四门前缀满足下述归一化条件，后两门分别允许使用全部此前读出。则第五空间中不可能有一列逐系数趋于 $A$，同时第六空间中有一列逐系数趋于 $G$。`sixth_impossible` 证明这个陈述，`fifth_subset` 证明第五空间的任何落在 $W$ 内的极限读出都在 $V+\langle A\rangle$ 中。两条结论在实数上成立，不排除复位置。

## 接口和前提

`Sequence` 的 `CoeffLimit` 逐个次数取实数极限。`Approaches S f` 要求存在一列逐系数趋于 $f$ 的实多项式，充分大指标时属于 $S_n$。`NormalPrefix P V4` 要求有
$$
 Q_n=X^4+\tau_n X^3,\quad
 E_n=\langle1,X,X^2,Q_n\rangle,\quad
 U_n=E_n+\langle H_n\rangle,\quad V_n=U_n+\langle T_n\rangle,
$$
其中 $\tau_n\to0,\ H_n\to H,\ T_n\to T$，充分大指标时 $H_n\in E_n^2,\ T_n\in U_n^2,\ V4_n=V_n$。没有要求 $T_n$ 的次数等于十二。

`fourth_square_limit` 证明第四空间平方中任何收敛列的极限在 $V^2$。`fifth_square_limit` 在另有第五实际门且第五空间逼近 $A$ 时，证明第五空间平方中任何收敛列的极限在 $(V+\langle A\rangle)^2$。`fifth_subset` 和 `sixth_impossible` 使用相同的前缀条件。这些接口不要求待排除的程序预先实现所选的四个固定乘法。从一般共享空间闭包提取前四门的收敛子列和归一化数据由 `ThreeShared` 的后续证明负责。

## 秩与坐标的连续提取

`Stability` 从一个固定旧空间的投影递归生成下一投影。对于新列 $p$ 和旧投影 $B$，选取 $p-Bp$ 某个非零的第 $j$ 行，以
$$
 l(f)=[X^j](f-Bf)/[X^j](p-Bp)
$$
为新坐标。新投影是 $Bf+l(f)(p-Bp)$。分母在极限不为零，故移动版本在充分大指标时也可用。`Pivots` 只在极限用不同首项次数证独立，`RowTable` 由此得到在新列上取任意指定值、在旧空间上取零的连续线性读数。

`Rank` 给出一般上界。若 $1\in S,\ p\in S^2$，则 $(S+\langle p\rangle)^2$ 位于 $S^2+pS+\langle p^2\rangle$。当 $p\ne0$ 时，交 $S^2\cap pS$ 至少含一维。零列另行处理。故新平方维数至多为旧平方维数加 $\dim S$。`Moving`、`Middle`、`Fourth`、`Gate`、`Fifth` 在上界处给出相同大小的独立列，最终秩依次为 $8,12,17,23$。其中 $TQ$ 与 $H^2$ 的首项相同，作 $TQ+TX^2-H^2=-HX^3$ 后出现第 11 行。第五空间平方增加的六个次数为 $25,26,28,32,36,48$。

## 统一的七次必要条件

以下是针对该显式例的代数证明。它把无穷位置和无界操作数直接包括在乘积恒等式中。`Readings`、`Observed` 在每个充分大的指标上选取十个实线性形式，对应
$$
 T^2,\ TH,\ TQ,\ TX^2,\ TX,\ H^2,\ HX^2,\ HX,\ QX^2,\ QX
$$
的坐标。此处省略指标 $n$。这些形式在 $V_n$ 和第十一列 $X^3$ 上均为零。$X^2$ 的平方为 $Q_n-\tau_n X^3$，不影响观测值。由 $E_n^2$ 的分解可知 $Q_n^2$ 只在最后两行被读到，记其值为 $k_1,k_2$。$H_nQ_n$ 只在后五行被读到，记值为 $\omega_0,\ldots,\omega_4$。

对一项读出，以上十个坐标依次记为 $m,a,b,c,d,p,i,j,x,y$。若读出是一个真实乘积加旧读出，用 $z$ 表示乘积中 $H,Q$ 的交叉系数。取 $u=\omega_0,v=\omega_1,w=\omega_3,k=k_1$，令 $N=2bc+kb^2,\ B=2ab$，并置
$$
 \begin{aligned}
 A_1&=-8uw-4v+2k,\\
 B_1&=-2(a^2w+Nu-4m(pw+xu))+Bv-2ac+4mi-kB,\\
 C_1&=2(a^2 x+Np-4mpx)-Bi.
 \end{aligned}
$$
将 $c,i,x,\omega_1,\omega_3,k_1$ 分别换为 $d,j,y,\omega_2,\omega_4,k_2$ 得第二组。`Eliminant` 中的 `side_zero` 所用恒等式为
$$
 mA_j z^2+B_j z+C_j=0\qquad (j=1,2).
$$
两式直接经交换环运算推出
$$
 \Phi=(A_1B_2-A_2B_1)(B_1C_2-B_2C_1)-m(A_1C_2-A_2C_1)^2=0.
$$
没有约去 $m$ 或假设任何输入的某一坐标非零。特别是 $m=0$ 也有此必要条件。

`Center` 对极限原始数据证明 $\omega_i=0,\ (k_1,k_2)=(-1,0)$。在 $v+\alpha A+\beta G,\ v\in V$ 上得到
$$
 \Phi=16\beta(\alpha^2+\beta^2)^3 .
$$
实数上的零点都满足 $\beta=0$。`Spread` 和 `Line` 证明系数随移动读出连续，且代入一个仿射实参数后次数至多七。于是任何第五门读出落在 $W$ 中的极限都只能在 $V+\langle A\rangle$。

## 邻近的第二方向与任意后继门

取实际第五列 $p_n\to A$，另取任意 $q_n\to G$。$\Phi_n(p_n+tq_n)$ 在 $t=0$ 处精确为零，除 $t$ 后次数至多六，逐系数趋向 $16(1+t^2)^3$。`Isolation` 用 $|t^j|\le(1+t^2)^3$ 对 $0\le j\le6$ 同时成立，证明即使七个系数各偏移一，仍全实轴严格为正。另有 $\Phi_n(q_n)\to16$。故 `Chosen.no_second` 得到充分大 $n$ 时对**所有**实数 $c$，$q_n-cp_n$ 都无法是一个 $V_n$ 乘积加旧读出。此处 $c$ 可以随 $n$ 无界增长。

`Delete` 选取线性映射，逐点固定 $V_n^2$，把 $p_n$ 乘 $X,X^2,Q_n,H_n,T_n,p_n$ 的六列全部消去。它保持已经在极限平方空间内的逐系数极限。`Sixth` 将第六门任意操作数展开为 $u+bp_n,\ v+dp_n$。消去六列后，只剩 $uv$ 及 $p_n$ 的倍数和旧读出。这就与前述统一排除矛盾。该映射只用于证明，未当作计算模型中的免费操作。

## 作者自检

新增模块为 `Sequence Stability Rank Pivots RowTable Moving Middle Fourth Gate Fifth Eliminant Readings Center Observed Spread Line Isolation Unique Delete Sixth`。单导入 `StructureCompetition.PencilSelection.Sixth` 可见全部 34 个 `PencilSelection` 模块。`Moving` 另依赖 `ThreeShared.Flag`，该依赖源码 SHA-256 为 `2e2892ee4cfa9b2dc32eeed6ae73277837a5f4b6a6f746ff3c076a7f11a622cd`。

34 份源码共 3438 行。按路径升序连接小写 SHA-256、两个空格、从 `StructureCompetition/PencilSelection/` 开始的路径及 LF，清单 SHA-256 为 `15a46b4cc42180759f154084ac67c417385e66e7cc7a2a9b75d4cdad6d742f1e`。Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。逐源单线程 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 全过。公开导入打印 318 个具名证明的公理。`import all` 核对 860 个互异常量，含 506 条定理常量和 318 份具名证明。每个 `collectAxioms` 与逐项 `#print axioms` 返回一致，只用 `propext`、`Classical.choice`、`Quot.sound` 的子集。逐模块 `leanchecker -v` 全部 34 项通过。

本批只建立显式例的上述排除接口。一般四十四次弱解的六门阻碍、该族的完整存在性、数值盒及所有预算的嵌套论证另计。上述核验由证明作者执行，独立复现另记。
