# SPACING　整数网格、最优值与近优菜单分布

本组对应 `SPACING.md`。命名空间为 `StructureCompetition.Spacing`。应用导入 `StructureCompetition.Spacing.Linear`，反例另导入 `StructureCompetition.Spacing.Counterexample`，二者共同覆盖本组全部模块。未改动原稿。

## 结论与原稿勘误

主定理成立。`spacing` 给出唯一 $c_*>c_0$ 满足 $\int_0^1 dx/G_{c_*}(x)=1$，并证明足够大规模时存在实际最优菜单、最优值趋于 $c_*$。任意最终可行且成本趋于 $c_*$ 的菜单序列都满足
\[
\frac{r_N}{k_N}\longrightarrow 1,\qquad
\sup_{x\in\mathbb R}\left|
\frac{\#\{j:1\le j\le r_N,\ x_j\le x\}}{r_N}
-\int_0^{\min(1,\max(0,x))}\frac{du}{G_{c_*}(u)}
\right|\longrightarrow0 .
\]
这包含最优菜单不唯一时的任意选择，未引入可微性或位置等距假设。

**原稿第 51 行所说的等价性有反例。** 第 51–57 行给出的序列检验是充分条件，逆向不成立。建议把开头改为 “A sufficient sequence test for condition 2”。反例在下文单列，原文主定理及两个应用按充分方向使用时均不受影响。

## 对接方式和量词

- `Core.lean` 的 `Problem` 使用独立问题序号 $N$、容量 `k N`、有限网格 `grid N`、成本 `cost N role x y`。`Role` 是首段与末段的两个布尔标记。`Menu.node` 以 $0,1,\ldots,r+1$ 编号，两个外层节点固定在 0 与 1，实际菜单是 $1,\ldots,r$ 处的严格递增位置。允许首尾间隔长度为零。`value` 对所有 $r+1$ 个间隔取最大，`optimum` 对实际可行成本取下确界，`exists_optimal` 用有限性证明可取到。`minCount` 默认为 1，取 0 可容许空菜单，取 `k` 可强制满预算。
- `Grid.lean` 中 `Fine.of_integer` 适用于 $\{i/d_N:0\le i\le d_N\}$，要求分母最终为正、$k_N\to\infty$ 且 $k_N/d_N\to0$。下取整误差至多 $1/d_N$。一般网格可用 `Fine.of_mesh`，只需两端最终在网格上且有统一 $o(1/k_N)$ 舍入误差。生成的点都在 $[0,1]$。
- `BoundedMenus` 把有界成本写成最终有统一上界。对非负谱代价这与一般有界性相同。`BoundedMenus.confined` 利用有界比较序列，逐规模选择子水平集中最大间隔的菜单，得到对整个子水平集统一的 `Confined`。反过来，`Assumptions.boundedMenus` 从主条件恢复原稿的有界序列。若直接证明任意发散的尺度间隔迫使成本发散，可调用 `LongGapLaw.confined`。
- `ThresholdLaw P c g` 对每个固定 $B,\epsilon>0$，在统一的充分大规模后，对所有实际出现的正长度间隔 $[x,y]$、$k_N(y-x)\le B$ 和任意 $z\in[x,y]$，证明两条含 $\epsilon$ 的弱不等式。零长度端段在下界中贡献零质量，上界构造保证两端严格分离，因而对零长度间隔无需额外假设。`Family c₀ G` 保留正性、联合连续、关于 $c$ 单调和总积分严格递减。两端极限只需推出一对从两侧夹住 1 的积分值，允许左端发散。可用 `Family.of_pointwise` 由 $G$ 的逐点严格递增和统一跨越 1 来构造。
- 对给定的极限成本 $L(v,x)$，`SequentialLaw P L` 的第一个自变量为尺度长度极限，第二个是左端点极限。允许分四种首尾标记分别检验，必须覆盖问题规模的任意严格递增子列。`SequentialLaw.threshold` 在 $[0,1]\times[0,B]$ 上提取收敛子列，利用 $k_N\to\infty$ 使任意采样点同趋左端极限。这里只需要 $L(v,x)\le c\Rightarrow v\le G_c(x)$ 及 $v<G_c(x)\Rightarrow L(v,x)<c$。`Assumptions.of_edge_limits` 则直接接受原稿的两组双向测试及长间隔发散。
- `Linear.lean` 的 `linear_spacing` 针对 $L(v,x)=vH(x)$。给定连续正函数 $H$ 以及上述网格、序列和长间隔条件，即推出最优值趋于 $J=\int_0^1H$，近优菜单位置的极限密度为 $H/J$。该接口未把具体谱代价的序列条件当成已证定理。

## 核心证明

`Profile.lean` 直接使用实区间积分。令 $F_g(x)=\int_0^x1/g$，$I=F_g(1)$。连续正函数在紧区间上有 $0<m\le g\le M$。每段的积分中值点 $z$ 满足 $(F_g(y)-F_g(x))g(z)=y-x$。由此无需在端点逐项求导。联合连续性通过将积分变量截到 $[0,1]$ 传给总积分，再利用中间值和严格递减得到唯一解。

`Prefix.lean` 对任意 $\delta>0$ 给出子水平菜单中每段的 $k_N$ 倍质量至多 $1+\delta$。前后缀求和覆盖了两端。若 $I>1$，取足够小的 $\delta$，则 $k_N I\le (k_N+1)(1+\delta)$ 对大 $N$ 不可能。`Quantiles.lean` 在 $I<1$ 时令 $d=\min(I/8,(1-I)/4)>0$，将 $k_N+1$ 等质量段的内部分点舍入到网格，使每点的 $k_N$ 倍累计误差不超过 $d$，两个墙点保持不动。每段的尺度质量从下由 $I/2-2d>0$ 控制，从上不超过 $1-2d$，故舍入严格保序、尺度长度有界并留出固定裕量。`Optimum.lean` 将上下界合并。

`Discrepancy.lean` 和 `Main.lean` 对 $c>c_*$ 的可行子水平菜单给出预算偏差和经验 CDF 偏差的共同上界
\[
1-I(c)+\delta+\frac{1+\delta}{k_N}.
\]
前后两端各至多多计一段，按实际数目 $r_N$ 归一。先选 $c$ 与 $\delta$，再取足够大 $N$，同时得到 $r_N>0$ 和整条实线上的一致收敛。

## 逆向反例

在 `Oscillation.lean` 和 `Counterexample.lean`，令 $N=k\ge2$，网格分母为 $k^2$，$c_0=1$，$G_c(x)=c/2$。定义
\[
C_k(J)=\max(2k|J|,d_k),\qquad d_k=0\ \text{若 }k\text{ 为偶数},\qquad d_k=1\ \text{若 }k\text{ 为奇数}.
\]
每个 $c>1$ 的阈值判定恰为 $k|J|\le c/2$，总积分为 $2/c$。选 $k$ 个位置 $\{1/k^2\}\cup\{i/k:1\le i<k\}$。这些位置的最大成本至多 2。若某菜单成本小于 2，则各段长度以网格步计至多 $k-1$，总长至多 $(k+1)(k-1)<k^2$ 步，矛盾。因此这是一列**逐规模精确最优**菜单。其首段左端始终为 0，尺度长度为 $1/k\to0$，成本在偶数子列为 $2/k$、奇数子列为 1。`Oscillation.threshold_not_sequential` 给出三项条件与精确最优性，并排除任何单值极限成本函数，甚至不要求连续。

## 核验

独立 WSL 副本，Lean 4.37.1，mathlib 提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。本组 13 个模块按依赖单线程执行 `lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false`，无诊断。独立导入后逐个执行 `#print axioms`，95 个公开定理、28 个定义、6 个结构及 1 个缩写共 130 项，公理均在 `propext`、`Classical.choice`、`Quot.sound` 的允许集合内。`lake env leanchecker -v` 对全部 13 个模块从导入重放通过。核验范围限本组模块。
