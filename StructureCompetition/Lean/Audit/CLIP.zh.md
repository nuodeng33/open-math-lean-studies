# §2　单个切分的精确 Schatten 距离

对应 `084c682f` 的 `CUBIC-MENUS.md` 第 3–10、63–70、78–84 行。导入 `StructureCompetition.CubicMenus.ClipDistance`，命名空间为 `StructureCompetition.CubicMenus`。基础接口沿用 `Metric.lean` 的 `Schatten`、`schattenEquiv`、`normCut` 及 `Cuts.lean` 的 `mem_cut_iff`。

## 核对结论

写 $y_i=\lambda_i^\uparrow(Y)$，从零编号，$q=n-p$，$0\le p\le n$。对任意 $Y$、实数 $t\ge1$、$b\ge0$，`strategyErr_normCut_rpow ht hb p Y` 证明
\[
\operatorname{dist}_t(Y,B_p)^t
 =\sum_{i<q}(y_i-b)_+^t+\sum_{i\ge q}(-y_i-b)_+^t .
\]
此处距离是 `strategyErr (normCut ht b) p (schattenEquiv 𝕜 n ht Y)`，实际使用换范数后的度量。证明未限制 $Y$ 为单位目标。`strategyErr_normCut_eq_tails` 将右侧写成 `highTail b t Y.sortedEig p.val + lowTail b t Y.sortedEig (n-p.val)`。`lowTail` 的参数是负侧保留数 $q$，因此其求和条件为 $q\le i$。

## 任意竞争矩阵的下界

`ClipBounds.lean` 第 32–105 行对任意 $Z\in B_p$，令 $d_j=\lambda_j^\downarrow(Y-Z)$，记 $z_i=\lambda_i^\uparrow(Z)$。对 $i<q$，由 $z_{q-1}\le b$ 及 $Y=(Y-Z)+Z$ 的 Weyl 不等式，
\[
 y_i\le d_{q-1-i}+z_{q-1}\le d_{q-1-i}+b .
\]
对 $i\ge q$，应用于 $-Y=-(Y-Z)-Z$，并用 $-z_q\le b$，得
\[
 -y_i\le -d_{n-1-(i-q)}-z_q\le -d_{n-1-(i-q)}+b .
\]
仅在相应块非空时才取 $q-1$ 或 $q$。两块各自反置是整个指标集的一个置换，因此每个残差特征值至多计一次。逐项取正部、升至 $t$ 次幂并求和，`clipExcess_sum_le_dist_rpow` 得出下界，未假定 $Y,Z$ 对易。

## 同谱基上的达到与边界

`ClipMatrix.lean` 第 22–111 行用 $Y$ 的正交或酉特征基，把前 $q$ 个条目替换为 $\min(y_i,b)$，其余替换为 $\max(y_i,-b)$。所得向量仍弱升序，`clipMatrix_mem_cut` 直接证明矩阵属于实际切分。残差对角元未必升序。`sortedEig_diag_sort` 用置换前后特征多项式相等恢复带重数的有序谱，`dist_clipMatrix_rpow` 因此给出等号。

`ClipDistance.lean` 第 21–45 行先对任意竞争矩阵证明极小性，再用 `strategyErr_eq_infDist_S` 与实际成员给出 `strategyErr_normCut_eq_dist_clip`。这不需要把任一闭包中的极限当作实际成员。最优矩阵未必唯一，例如 $n=2,p=1,Y=cI,c>b\ge0$ 时，两种对角次序 $(b,c)$ 与 $(c,b)$ 都最优。

第 49–107 行证明 $b\ge0$ 时两侧至多一侧贡献正误差。若前块已有 $y_i>b$，后块一定都大于 $-b$。$p=0$、$p=n$、$b=0$、$t=1$、端点相等和重特征值均覆盖。非负假设对于两尾互斥有实际作用。若取 $b=-1,n=2,p=1,Y=0$，两条尾和都为 1。这里 $b=0$ 表示切分集合的极限，零参数立方本身的分量另见 `CUBE.zh.md`。

## 核验记录

在私有 WSL 副本上，先按依赖次序编译 `Threshold`、`Mass`、`Flat`、`Folds`、`Cuts`、`Cover`、`Metric`，再检查三个新增模块。Lean 4.37.1，mathlib 提交 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。

- 单线程 `lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false` 编译三个新增模块，无诊断。
- 单独导入并核对 17 个公开定理及 5 个定义的 `#print axioms`，22 项全部在 `propext`、`Classical.choice`、`Quot.sound` 的允许集合内。
- `lake env leanchecker -v` 对 `ClipBounds`、`ClipMatrix`、`ClipDistance` 从导入重放，三项均通过。这里不主张已核验其余菜单优化。

| 文件 | SHA-256 |
| --- | --- |
| `ClipBounds.lean` | `47df502ca51fbfc34283e3474e87c0f996362dea905917e51da72c78befa22dc` |
| `ClipMatrix.lean` | `3298d319243108d31f240ba5f8795b99ba87be8241714a1b576117257ec40e3e` |
| `ClipDistance.lean` | `95badb26b2c57e12790d26574af8ed8080717464bfbdd70370f31ec35dbc2535` |
