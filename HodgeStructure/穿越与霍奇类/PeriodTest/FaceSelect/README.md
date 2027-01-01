# 对固定点压缩活跃行，保留零锥检验

本包核验第 1484–1485 份中用到的离散等号选择、有限维行压缩、齐次取项、松弛单项式的实际取值与总费用，以及在写明的轨道分离输入下的次数推导。它不把最高权表示论、射影轨道构造、Derksen 生成定理、霍奇猜想或广义霍奇猜想列为已形式化结论。

## 最短入口

* `FaceSelect.all_active` 只要求非空可行集所在的正次数集 $M$ 对加法封闭。$M$ 允许有任意空缺，无有限生成、闭实锥、饱和或零元假设。取等行数达到最大的 $d$ 后，所有在这些行上也取等的 $e\in M$ 自动满足全部不等式。若有负行，沿 $d$ 加 $e$ 的方向在首次触及新边界时清除分母，用 $ad+be$ 得矛盾。见 [首次碰壁](./FaceSelectWall.lean)及[全体活跃行](./FaceSelectActive.lean)。
* `FaceSelect.active_basis` 允许行在任意有限维有理空间中。保留原活跃行的一部分，其数不超过空间维数。`FaceSelect.compress` 用 $L_i(d)=\sum_j A_{ij}u_j(d)$ 的实际整数表，故保留至多 $|J|$ 行。$u$ 是从原细次数提取的辅助字母次数。见[选行](./FaceSelectRank.lean)。
* `FaceSelect.detect` 将给定点 $x$ 处各独立等号组的次数 $N$ 检验，变成 $(x,y)$ 处所有松弛不变量的 $(1+|I|B)N$ 检验，$A_{ij}\le B$。$y_i$ 可以为零。`FaceSelect.from_sum` 允许输入任一非零取值的有限细齐次和。见[求值](./FaceSelectEval.lean)、[费用](./FaceSelectBudget.lean)、[零锥传递](./FaceSelectTransfer.lean)。

## 轨道输入和接口

[总入口](./FaceSelectNull.lean) `FaceSelect.null_bound` 仅对约化群、半单群等几何应用中的下列构件作条件性处理。

1. $G$ 记录每个细次数上的候选多项式、普通次数代价和乘法封闭。在第 1485 份，余半单群的不变性与原有等式 $Bd=0$ 都放进 $G$。$J$ 为原字母权坐标，$I$ 为不等式行，$u$ 取 $z$ 各次。其各项非负、和不超过总代价。$(x,y)$ 的 $x$ 是补松弛变量前的求值代数同态。输入非零式需已按这些细次数分解。
2. 对任一独立行组 $s$，$|s|\le|J|$，只在 $x$ 已有对应正次不变量不消失时，才需 `Projected` 输入。它给出轨道上为零的分离方程 $f$、次数 $\delta$、原点取值非零、对应的消失空间 $W$，以及保持 $W$、常数一和原点零值的线性投影 $P$。要求 $Pf$ 属于常数和次数至多 $\delta$ 的等号不变齐次项的线性张成。此为 [Pineda Montoya，Lemma 10.4](https://hexagonmath.org/pdf/2612.03733v1#page=43) 的几何及完全可约性输入。另需给出方程的 Hilbert 函数上界 `Box`，不预置 $\delta$ 的次数界。这里 $P$ 可取整个多项式环的 Reynolds 投影，$W$ 可取所有在轨道闭包上为零的多项式。

3. [增长估计](./FaceSelectOrbit.lean)与[次数上界](./FaceSelectDegree.lean)以纯自然数比较推出
   $\delta\le (r+t+|J|)!\,m^r(2M)^{t+|J|}$。
   $r$ 是加法参数上限，$t$ 是**预留给原等式**的乘法参数上限，$m,M$ 是两种变量的逐参数次数上限。仅选中不等式行的额外乘法参数至多 $|J|$。[投影取项](./FaceSelectReynolds.lean)从 $x(Pf)=0$、$o(Pf)=o(f)\ne0$ 提出原点为零、$x$ 非零的一份正次细齐次项。补回 $y$ 的相应幂后，结论给出非零式及总次数上界
   $$
       (1+|I|B)(r+t+|J|)!\,m^r(2M)^{t+|J|}.
   $$
4. 对第 1485 份可取 $r=125b,\ t=b,\ |J|=b,\ |I|\le b!,\ B=M$，并取 $m$ 为文中的 $a$。该接口为原等式单独留出参数，足以达到第 1485 份的界。第 1484 份若原等式与活跃行合并后线性相关，还可以手工按联合秩节省参数。一般的选行引理允许直接对合并行使用，并把原等式加入必取零的索引集。此处总入口没有把合并后节省的常数额外计入。

## 回放

工具链由 [lean-toolchain](./lean-toolchain) 固定。用 `python verify.py --fresh --packages <packages>` 指向已有构建的依赖目录，或使用默认的相邻 Lean 工程依赖目录。要求包版本与 [verify.py](./verify.py) 中固定值一致。每次都会在新临时目录以 `--trust=0 -j1 -DwarningAsError=true` 编译、核对公理、检查[证明项路径](./PATHS.txt)，再逐模块和 `leanchecker --fresh` 回放。

本包有 10 个证明模块和 1 个审计入口。52 项声明中有 31 条定理。主结论到其余 30 条定理的实际证明依赖均在检查范围。通过内容见 [AUDIT.txt](./AUDIT.txt)。
