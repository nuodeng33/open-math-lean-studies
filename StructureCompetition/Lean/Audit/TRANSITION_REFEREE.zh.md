# 第八章第三关复审　矩阵三次映射的相变与分支计数

复审日期为 2026-12-22。研究原件为 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [CUBIC-TRANSITION](../../CUBIC-TRANSITION.md)、[CUBIC-MENUS](../../CUBIC-MENUS.md) 与 [SPACING](../../SPACING.md)。本报告接续[网格及算术复审](GRID_ARITHMETIC_REFEREE.zh.md)，独立复算有限边的两种极限、矩阵回接、积分常数及连续满呈示下的标签分布。属于模型辅助数学复审。内核重放、编译诊断和公理依赖另行验收。

**裁决**　所列 30 个新增模块的数学结论通过本轮复审。两种标度在原矩阵问题中的接入已补齐，所需的 `Fine`、`SequentialLaw`、`LongGapLaw` 由具体问题自身推出。旧审稿指出的 `SPACING` 末段逆向断言仍有反例，这里全程只用充分方向。补充的分支定理适用于误差达到原最优渐近常数的菜单。对每个连续满呈示都能作标签选择，各呈示能否达到这个常数则是另一项存在性问题。

## 范围与版本

以 `StructureCompetition/Lean` 为根，只对 `StructureCompetition/CubicTransition` 下新增的 Lean 模块计数。摘要按 POSIX 相对路径字典序排列，每行由小写文件 SHA-256、两个空格、相对路径和 LF 组成，再取 SHA-256。

|批次|增量|行数|增量摘要|
|---|---:|---:|---|
|`chapter8b` 至 `chapter8c`|19|1896|`419f6fd60dd53ea0d9a2fc07d6296a632bb0f1153a59e9e5768cd48aae2cfbad`|
|`chapter8c` 至 `chapter8d`|9|981|`6f9269bf4c6a0747d51e69e5c7e3f4576bae280701867c3f9da3f6f80dd275ff`|
|`chapter8d2` 后标签补充|2|241|`c8e96f3d0bb3ed3e652c7cef7d75f80f7e7aa42aa9d9d456b255a3d50c1b4038`|

两次归档递增均未改变先前的相变模块。`chapter8d` 与 `chapter8d2` 档案中只有 `verify.py` 内容不同。加入 `Assignments`、`ComponentLabels` 两模块后，含原有 12 个轮廓及接口模块在内的 42 个文件整体摘要为 `db9c9c25827ac362d895e6464634d2574787dbf42940e61acfa89bd5f5a0ed48`。

- 第一批核读 `Allocation`、`Coverage`、`PathGrid`、`PathValue`、`Transfer`，以 `Fixed` 为前缀的 `Scale`、`Normalize`、`Upper`、`Round`、`Witness`、`Law`、`Tangent`、`One`、`Zero`，以及 以 `Integrals` 为前缀的 `Convergence`、`Expansion`、`Moment`、`One`、`Two`。这些前缀直接与后缀拼接为文件名。
- 第二批核读 `FixedMinimum`、`FixedUniform`，以及 以 `Critical` 为前缀的 `Scale`、`Necessary`、`Upper`、`Split`、`Witness`、`Law`、`Matrix`。
- 标签补充还检查了 `StableCore/CoreEquivalence`、`CubicMenus/Native`、`CubicMenus/Cuts`、`Symmetric/RawThinNative` 和菜单误差定义中实际用到的接口。已有的谱剪裁、矩阵分支分类、紧集最坏误差及网格分布定理作为前置结果。

## 一　量词与原始问题

固定实数 $1\le t<\infty$ 及实或复标量域。维数 $n=d(N)$ 最终为正，预算 $k=k(N)\to\infty$，$k/n\to0$，不要求两列单调。每个 $N$ 对应同一张三次映射及同一谱折高 $b=2a^3$。改变该项内的候选分支不允许改变映射。测试集 $K_N$ 最终紧，包含单位球面且包含于闭单位球，距离与测试使用同一 Schatten $t$ 范数。

|原件情形|矩阵结论|附加量词|
|---|---|---|
|固定 $0<\zeta<1$，$b=\zeta n^{-1/t}$|`fixed_matrix_limit` 给出 $k W_R^t,k W_M^t\to J_t(\zeta)$|最终 $a>0$ 且折高相等|
|固定 $\alpha<1/t$，$b=n^{-1/t}(1+\alpha/k)$|`critical_matrix_limit` 给出 $k^{t+1}W_R^t,k^{t+1} W_M^t\to c$|$c>0$ 是 $\int_0^1 1/G_c=1$ 的唯一解，折高最终为正，故可由等式推出 $a>0$|
|$n^{1/t}b\ge1+1/(tk)$|`high_fold_zero` 给出 $W_R=W_M=0$|逐个 $n,k\ge1$，$a>0$，含等号。`critical_zero` 用于 $\alpha\ge1/t$|

这里 $R,M$ 为原映射的稳健分支与稳定核分支。跨呈示的最优值还用已有的 `cubic_presentation_isLeast` 及 `all_presentations`。前者对有非空菜单的呈示取实数误差，后者对无菜单的呈示取扩展值 $+\infty$。取集合最小元的表述使用同一宇宙层级，逐个比较容许任意层级。下述统计结论对所有达到原问题渐近最优值的可行菜单逐序列成立，无等间隔假设。正水平下“渐近最优”指**缩放后的误差幂收敛到同一个常数**，也可由误差与最优误差之比趋于一推出。单有未缩放差趋于零不够。

`CutLimit` 量化于随 $N$ 变化的有限切分集合 $T_N\subseteq\{0,\dots,n\}$。只需最终非空且至多 $k$ 项。它给出 $|T_N|/k\to1$，以及
$$
 \frac{\#\{p\in T_N:p/n\le z\}}{|T_N|}
   \longrightarrow \int_0^{\min(1,\max(0,z))}\! D(x)\,dx
$$
在整条实轴上一致成立。固定折高时 $D=H/J$，临界时 $D=1/G_c$。`CutLimit.of_menuErr` 的陈述要求每项非空，供依赖于非空证明的 `menuErr` 使用，有限段可任意填补。这里证明的是经验分布函数一致收敛，未推断逐个相邻间距的比值都趋于一。

**有限值回接。** `Tracks` 逐个对应 $r$ 个有效节点，忽略 `Menu.node` 在有效范围外的任意延伸。墙为第 0、$r+1$ 个节点。中间节点严格增加，选中 0 或 $n$ 仍可以产生零长外边。左端反射用 $n-q$，右端用 $p$，内边由有序相邻的两个实际切分决定。只选一项时两条外边都参与最大值。内边碰到墙仍用双尾检验。例如 $n=2,t=1,b=1/4$，从 0 到 1 这段若为内边则没有两个正尾，代价零。若为首外边则 $u=1$ 给代价 $1/4$。`pathCosts_iff` 保留这一区别。

`value_eq` 使用边值非负、正实幂递增及缩放系数非负，将最大边代价与缩放顺序交换。`optimum_eq` 一侧取实际最优切分的网格菜单，另一侧把每个可行网格菜单送回切分路径。`cubic_optimum_eq` 接回原矩阵误差。`empirical_eq` 用基数双射保留等号计数，所以墙节点和单点菜单也适用。

**精确覆盖。** 令 $m$ 为满足 $m\le n$ 且 $m b^t<1$ 的最大非负整数。由伯努利不等式 $n b^t\ge1+1/k$，故 $m(1+1/k)<n$，即 $m< k(n-m)$。这比推出 $\lfloor m/(n-m+1)\rfloor+1\le k$ 所需的 $m<k(n-m+1)$ 更强。严格号来自原计数本身。此为充分阈值。例如 $n=2,k=t=1,b=1/2$ 时 $m=1$，单个切分 1 即达零误差，而 $nb=1<2$。

## 二　固定折高与临界漂移的边极限

下文用 $x=p/n,y=q/n$ 表示 Lean 中的两个节点，故原件右侧的权重记为 $1-y$。令 $G=k(y-x)$、$\delta=k/n$、$U=\delta u,V=\delta v$。对正长内边，整数检验 (E) 保留 $u,v\ge1$ 及 $S=U+V\le G$。对外边单独使用单项必要条件。下界构造可先同时使两项可行，再在外边舍去非负的多余项。双项只是这里的充分条件。

### 固定折高

代 $w^t=c/k$ 于 (E)，得到
$$
 (x+U/k)B_\zeta(c,U)+(1-y+V/k)B_\zeta(c,V)\le1,
 \qquad B_\zeta(c,U)=(\zeta+(c/U)^{1/t})^t .
$$
`FixedScale` 逐项消去 $n$。以下按上、下界各自的量词核对。

1. 去掉两个非负小项，令 $\rho=x+1-y$。当 $\rho>0$ 时改用 $\zeta'=\rho^{1/t}\zeta$、$c'=\rho c$，权重 $x/\rho,1-x/\rho$ 恰好和为一。将真实总长 $S$ 化作单位长，得到
   $$
   c\le G H_{\zeta'}(x/\rho)/\rho .
   $$
   单项情形以 $H_{\zeta'}(0)=H_{\zeta'}(1)=(1-\zeta')^t$ 作同一估计。满区间可能有 $\rho=0$，故不允许在所有有限边上直接相除。`fixed_eventually_below` 只在 $G$ 有有限极限的子列上使用该式，此时 $\rho=1-G/k\to1$，归一化合法。`tendsto_fixedH` 的联合连续性允许 $x/\rho$ 趋于任一端点。
2. 给定 $0<c<G_0H_\zeta(X)$，在 $c/H_\zeta(X)$ 与 $G_0$ 之间取 $g$，由 $c/g<H_\zeta(X)$ 取固定的正分配，保留长度和质量两处严格余量。`fixed_round` 对每个固定正目标长度 $U$ 使用 $\delta\lfloor U/\delta\rfloor$，误差至多 $\delta\to0$ 且整数最终为正。无需抽取整数最优分配的极限。$G_0=0$ 时下界由实际成本非负给出。
3. 若 $G\to\infty$，对任一给定 $c>0$，取两条相等的目标长度 $U>c/(1-\zeta)^t$。舍入后各括号小于一且总长最终可放入。两项系数和不超过一。`fixed_long_gap_law` 因而得到发散，适用于碰墙的内边及真正外边。

`FixedMinimum` 加强了原件 (5) 之前的最小化步骤。内点 $0<x<1$、试探高度 $h>0$、目标值 $\le B$ 强制 $xh\le sB$ 与 $(1-x)h\le(1-s)B$，所以有界极小化序列的聚点在开区间中。$h=0$ 时任意内部分配给出 $\zeta^t$。在较大高度的极小点比较两高度，得到严格单调性。`fixedMinimum_eq_one_iff` 把其值为一与高度恰为 $H$ 双向相连。`fixedObjective_walls` 的发散要求极限权重为内点且极限高度为正。例如 $x=0$ 时令 $s\downarrow0$，目标趋于有限的 $(\zeta+h^{1/t})^t$，通常没有开区间内极小点。

### 临界漂移

代 $w^t=c/k^{t+1}$。记 $Z_U=\alpha+c^{1/t}U^{-1/t}$，$D_k(z)=k((1+z/k)^t-1)$，则完整质量条件等价于
$$
 S+(x+U/k)D_k(Z_U)+(1-y+V/k)D_k(Z_V)\le G .
$$
若 $z_k\to z$ 则最终 $1+z_k/k>0$。在 1 和 $1+z_k/k$ 两处各作一次切线可得
$$
 t z_k\le D_k(z_k)\le t z_k(1+z_k/k)^{t-1}.
$$
负增量也保持此方向。`increment_tendsto` 只对有极限的增量夹逼。上界中 $U$ 或 $V$ 可能趋零，故有限必要条件直接用左侧不等式。

令 $r=t/(t+1)$，$m=x^r+(1-y)^r$。对非负权重 $x,z$ 和正长度 $U,V$，独立最小化 $xU^{-1/t}+zV^{-1/t}$，在固定 $S$ 时下确界为 $(x^r+z^r)^{1+1/t}S^{-1/t}$。两权重均正时分配比为 $x^r$ 比 $z^r$。一项权重为零时可用正长度逼近该值。取 $z=1-y$，得到
$$
 t c^{1/t}m^{1+1/t}S^{-1/t}
 \le G-S-t\alpha+t\alpha(G-S)/k .
$$
`CriticalNecessary` 用 $\widehat G=G+|t\alpha|G/k$ 控制误差，对两种漂移符号都有效。乘幂前右端取非负部分，且 $S\le G\le\widehat G$，所以
$$
 c\,m^{t+1}\le
 \max_{0\le s\le\widehat G}s
 \left(\frac{(\widehat G-s-t\alpha)_+}{t}\right)^t .
$$
`critical_cost_upper` 对实际最大边误差应用此式，零误差分开处理。外边以单项得同一界。全程不除以可能消失的权重。在有界子列上，$G\to G_0$、$x\to X$ 给出 $y\to X$ 及 $m\to M(X)>0$，此时才作除法。

对 $0<c<L(G_0,X)$，`critical_spare_split` 先在开区间 $0<S<G_0$ 取严格优于 $c$ 的分配总长，再用 `critical_weight_slack` 得两个正长度，长度与极限质量各有正余量。即便最大点在 $S=G_0$ 也可由连续性向内移。网格舍入后两条增量各自收敛，故 `critical_mass_iff` 最终恢复原检验。若 $G\to\infty$，取 $U=V=\delta\lfloor1/\delta\rfloor\to1$，则 $2U+\max(D_k(Z_U),0)$ 有界，最终小于 $G$，给出 `critical_long_gap_law`。

`critical_sequential_law` 对所有固定 $\alpha\in\mathbb R$ 成立，包括零平台与两段接合处。$G_0<-\alpha$ 时最优总长截在 $G_0$。取 $t=1,\alpha=-2,G_0=1,X=1/2$，实际极限为 1。若漏掉 $S\le G_0$ 会得到 $9/8$。只有进入正积分水平及其分布时才需要 $\alpha<1/t$。

**一致性的范围。** `edge_limit_uniform` 对每种有限角色在坏子列上提取 $(G,x)$ 的收敛子列。任意 $z\in[x,y]$ 与 $x$ 的距离至多 $B/k$。极限轮廓连续，故固定的误差下界不可能保持。`fixed_uniform_edge_law`、`critical_uniform_edge_law` 再对重合节点单独验证零值。二者都是固定参数、任意有限上界 $B$、任意 $\varepsilon>0$ 后，最终对**所有实际边及边内所有样本点**成立。没有要求端点导数一致收敛，也没有让 $\alpha,\zeta,t$ 随指标漂移。

## 三　积分常数与两种端点极限

第一批的 `IntegralsOne`、`IntegralsTwo` 分别用三角原函数和半圆面积。我另用同一个换元核对两式。令 $p=1+1/t$、$D=u^p+(1-u)^p$、$x=u^p/D$，则 $dx=p[u(1-u)]^{1/t}D^{-2}\,du$，$M(x)=D^{-1/p}$，故
$$
 I_t=p\int_0^1 [u(1-u)]^{1/t}D^{t-2}\,du.
$$
$t=1$ 时令 $v=2u-1$，被积式化为 $1/D-1$，积分为 $\pi/2-1$。$t=2$ 时为 $(3/2)\sqrt{u(1-u)}$，积分为 $3\pi/16$。

当 $0\le\alpha<1/t$ 时 $G_c=(t+1)c^{1/(t+1)}M+t\alpha$。将 $1=G_c/G_c$ 积分，代入 $\int 1/G_c=1$，即得 `critical_moment_identity`
$$
 (t+1)c^{1/(t+1)}\int_0^1 M/G_c=1-t\alpha .
$$
因 $M\ge1$，根至多为 $(1-t\alpha)/(t+1)$。当 $\alpha\uparrow1/t$ 时，$G_c\to1$ 且最终 $G_c>1/2$。由 $M\le 2$ 可取公共上界 4。`critical_levels_first_order` 给出每个 $\alpha<1/t$ 上唯一的正水平，根与 $1-t\alpha$ 的比值趋向 $(2t+1)/(2(t+1)^2)$。该结论不要求水平对漂移可微。

当 $\zeta=0$ 时括号化简为 $h/s$ 与 $h/(1-s)$，消去 $t$。`fixedH_zero` 至 `fixedJ_limit_zero` 得
$$
 H_0(x)=(\sqrt{x}+\sqrt{1-x})^{-2},\qquad
 \lim_{\zeta\downarrow0}J_t(\zeta)=\pi/2-1 .
$$
当 $\zeta\uparrow1$ 时令 $h=H_\zeta/(1-\zeta)^t$。`fixedH_divided_upper` 对每个可行高度在 1 处作切线，直接得到 $h\le M^{-t-1}$ 的上确界估计。对严格较小的正试探值取固定正分配 $s,1-s$，使 $x(h/s)^{1/t}+(1-x)(h/(1-s))^{1/t}<1$。加权目标对 $\zeta$ 在 1 的左侧邻域因此严格小于 1。`fixedH_limit_one` 包括两端权重。`unit_integral_limit` 用逐点极限和共同界 1 推出 $J_t(\zeta)/(1-\zeta)^t\to I_t$。

这是两组**先固定参数得到的常数**的单侧极限。第一式允许整数检验延拓到零折高，不能据此把零参数三次映射的分支数当作正参数的分支数。第二式也没有交换 $k\to\infty$ 与 $\zeta\uparrow1$ 的顺序。漂移尺度上的同时极限由第二批独立给出。

## 四　连续满呈示与重复标签

`component_labels` 允许任意拓扑空间 $Q$ 和连续满射 $q:Q\to\operatorname{Herm}_n$。对 $g=\operatorname{cubic}_a$、$a>0$，稳健分支与稳定核分支分别得到一个标签函数。`robustComponent_maps_into_stableCore` 和 `stableComponent_maps_into` 将 $g\circ q$ 的整条分支送入 $g$ 的某一条稳定核分支。理由是满射保持总值域，连续性允许把下层邻域拉回，从而把上层具有相对开像性质的集合送入下层稳定核。连通像只能落在其一个连通分支中。这里没有用到 $q$ 是开映射。再用 `cubic_loci`、输出空间的同胚及 `cut_of_component`，即得每个实际分支的**整个非空输出**都由某一个切分支配。

- 标签函数事先固定，对目标点不作改变。同一分支可能有多种选择。例如 $n=1$ 时标量三次映射的中间分支输出 $(-b,b)$，可被两种切分容纳。不同分支也可以被赋予相同标签。`ComponentLimit` 对每一列满足 `Labelled` 的选择都成立。
- 令选中的分支集合为 $T$，去重后的标签集合为 $U=f(T)$。由闭包单调性，以及各分支输出非空，`Labelled.menu_le` 给出 $\mathrm{err}(U)\le\mathrm{err}(T)$。另一方面 $|U|\le |T|\le k$，故切分最优值不大于 $\mathrm{err}(U)$。同一非负尺度乘以 $t$ 次幂后，若右端收敛到原最优水平，中间项也收敛到它。此处的 `componentError` 只给有限段的空菜单补一个总值，假设仍要求菜单最终非空。
- 记 $m=|U|,r=|T|$，给定阈值 $z$，分别令 $X,Y$ 为位置不超过 $z$ 的去重数与保留重数的数目。则 $0\le X\le m$ 且 $0\le Y-X\le r-m$。于是
  $$
   \left|\frac Xm-\frac Yr\right|
    =\frac{|(r-m)X-m(Y-X)|}{mr}\le 1-\frac mr .
  $$
  `assigned_error` 中补集计数保证了第二个上界。由 $m/k\to1$ 夹出 $r/k\to1$，故重复造成的误差一致趋零。并未得到每个有限菜单均无重复，也没有为每个分支指定唯一标签。

`fixed_component_limit` 与 `critical_component_limit` 使用 `component_labels` 提供的贴标条件即可应用于连续满呈示。原映射对应恒等呈示。前者一般定理允许 $\zeta=0$，但正参数三次映射的贴标引理要求 $a>0$。后者显式给定 `IsLevel`，其存在唯一性由 `critical_edge_spacing` 保证。两个条件性分支结论均不保证每个呈示都存在达到同一常数的菜单。例如 $n\ge1$ 时把原输入空间改取离散拓扑，恒等集合映射仍是到原输入的连续满射。每个非空子空间中单点都开，像单点在满值域的 Schatten 空间中不开，因而没有非空的相对开映射限制，稳定核与稳健域都空。此例不满足菜单最终非空的前提。

## 五　独立整数复算

在 `StructureCompetition/Lean` 下用 `python3 -B Audit/transition_referee.py` 可复跑[附脚本](transition_referee.py)。脚本只用 Python 3.10 以上标准库，独立按 (E) 做整数与有理数运算，未调用 Lean 代码。取 $t=1,b=A/B$。对给定的内边和正整数尾长令 $h=p+u,\ j=n-q+v$，直接解出候选
$$
 w=\frac{(B-A(h+j))uv}{B(hv+ju)} .
$$
单侧边令 $h=n-g+u$，候选为 $(B-Ah)u/(Bh)$。各自连同 0 一起取最大，所有正整数尾长都枚举到，允许 $u+v<g$。

- 取 $n=1,\ldots,9$，$1\le k\le n+1$。固定折高组取 $\zeta=0,1/4,1/2,3/4$，其中零值只测延拓的整数问题。临界组取 $\alpha=i/2$、$i=-4,\ldots,3$ 并跳过折高非正者。得到 216 组固定和 396 组临界输入。对每一组枚举所有大小 1 至 $k$ 的切分子集，再独立用按路径长分层的瓶颈动态规划核对最优值，并与整数零覆盖公式交叉核对。合计 133983 个可行菜单，全部相符。
- 零误差共 265 组。其中 108 组达到或超过充分阈值，含 54 组恰好等于阈值，另 157 组在阈值以下。按脚本顺序记录 `n k regime b brute`，空格分隔，每行末尾 LF，约分后分母为一时只写整数。612 行的 SHA-256 为 `6d50b8da6e2c995aec83bd9f145268bdfe3dab941a9a12eae6d476c9de9f7965`。
- 再取 $n=k^2,\ g=k,\ k=8,32,128,256$。逐一比较中心内边、首外边、以零为左端的内边。临界组 $\alpha=-2,-1,0,1/2,1$ 乘以 $k^2$，固定组 $\zeta=1/2$ 乘以 $k$。表中列出最后一组 $k=256$ 的精确值，后三列均为缩放后数值。

|参数|中心内边|首外边|接触左墙的内边|
|---|---:|---:|---:|
|$\alpha=-2$|$1$|$2$|$256/129$|
|$\alpha=-1$|$1/2$|$1$|$128/129$|
|$\alpha=0$|$64/511$|$128/511$|$8128/32767$|
|$\alpha=1/2$|$515/16336$|$515/8168$|$32447/523264$|
|$\alpha=1$|$0$|$0$|$0$|
|$\zeta=1/2$|$1/4$|$1/2$|$64/129$|

最后取 $n=4$，分支数 $r=1,\ldots,7$，枚举每个分支到五种标签的全部函数。对每个赋值枚举阈值 $j/4,\ j=-1,0,\ldots,4$，覆盖阶梯分布函数的全部取值区间。97655 种赋值中 97330 种有重复，585930 次去分母后的整数不等式都成立。该测试检查分布误差界，不假设所有赋值都能由某一矩阵呈示产生。

有限实验用于检验符号、两种边的角色、等号和重数。任意实指数、无限序列极限与拓扑分支的论证见前四节。

## 六　8f 增量补审

追加复审日期为 2026-12-22。`chapter8e-lean.tar` 的 SHA-256 为 `2201ab3544fd44c2191026f031043ce6bcdce51fa4a394ae8e09e9d27f44ea38`，`chapter8f-lean.tar` 为 `8dbc05cb1e2a5c4597ee69a50defdfd18efdea00fdb881739a09dfe8a672b88a`。按前述算法，8f 的 42 个相变源码总摘要为 `91c01dca37cce2159d4842f809e1516cd37e11345e3fa9eda703b42c65f02daf`，其中发生改动的两个源码合计摘要为 `a1dec57c420129f9788abd429dea01491000c10387b8d4ee4f4aaaf419a3fb67`。前文的批次摘要继续指向当时核读的版本。

|8f 文件|SHA-256|
|---|---|
|`CubicTransition/CriticalScale.lean`|`ae6337b11791923ae583e58c8e1dba24787b2c2abe931554d708daf2a265e861`|
|`CubicTransition/CriticalLaw.lean`|`d874a0a0eb846d1ae606f175b3db844127c054cef6a3573621bab143ecb6f894`|
|`Audit/AxiomsCubicTransition.lean`|`443078c2ad991f7c73c413ba7bb01024587a6812bb490f163211ab358e3932c9`|

**裁决**　两条新引理与三处调用通过。核对 `Spacing/Core`，`Problem.Edge` 只需一个有效菜单、一个合法边索引、相同端点及相同角色。`edgeProblem` 的最小菜单长度恒为 1，网格与预算由 $d,k$ 决定。`edge_change` 原样保留这些证据，允许任意改换折高和伸缩系数。它没有比较边代价。例如 $d=2,k=t=1$，只选计数 1，首外边在伸缩系数为 1 时，折高从 $1/4$ 改为 $1/2$，边相同但代价从 $1/4$ 降到 0。

`critical_edge_fixed` 在同一指标 $N$ 取 $\zeta=1+\alpha/k(N)$，只转移边的可出现性。即使 $\zeta\ge1$，以下三处也都只使用有限公式，不要求固定折高极限定理的 $\zeta<1$。

1. `critical_pair_bound` 的缩放等式来自 `critical_factor` 并显式要求 $k(N)>0$。正尾长、合法总长和质量检验另行传给 `fixed_pair_bound`。
2. `critical_sequential_law` 的负下界分支只需原有限成本非负，$1+\alpha/k(N)$ 最终为正。
3. `critical_uniform_edge_law` 的零长分支在相同菜单和边角色上使用 `fixed_cost_degenerate`，再乘伸缩系数。不存在将正长内边误作外边的转换。

两个问题的成本序列没有被整体识别成相等。其余 40 个相变文件无变化，原有定理陈述未改。公理清单增加两条 `#print axioms`，本段只核对入口与数学含义。
