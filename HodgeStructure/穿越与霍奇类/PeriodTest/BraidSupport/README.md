# 两组反射与一枚动分歧

本包对应手证第 274 份。核验两枚交换反射作整扭转后的增量、端点之间的读数表，以及从一枚非零方向到整个辛李代数的线性论证。代数几何、交叉同态与上同调的对应、单值群及其 Zariski 闭包、从李代数回到辛群、霍奇类及代数循环都留在手证。包内不假设有霍奇猜想的证明。

## 输入与结论

[主入口](./BraidSupportMain.lean) `BraidSupport.one_moving` 用有限有序集合 $I,J$ 作两组小圈标号，$K,L$ 是两张反射空间的基标号。矩阵 $A$ 的第 $i$ 行为 $\lambda_i$，$B$ 的第 $j$ 列为 $\mu_j$ 的坐标列，$a_i,b_j$ 是法向量。条件 $PA=1,BR=1$ 表示两组泛函张满各自对偶。$X$ 每行为 $x_i$，$Y$ 每列为 $y_j$。总空间 $V$ 是抛物一次的有理向量空间，$Q$ 是非退化交错型。以下只把指定的拓扑信息作为输入。

* 每个 $x\in V$ 选取一份代表表。若其矩阵为 $A T,T B$ 则 $x=0$。没有要求每张表都对应真实上同调类。
* 线性读数 $f_{ij}$ 是 $X B-A Y$ 的对应位置。方向 $v_{ij}$ 的代表表仅需等于[内部与端点表](./BraidSupportStencil.lean)加任意共同余边界。$x\mapsto x+f_{ij}(x)v_{ij}$ 保交错型。给定算子子空间 $H$ 对这些算子及逆算子共轭稳定，且包含某一枚 $v_{ij}f_{ij}$。在应用中，$H$ 取一枚动点单值正规子群的闭包李代数。其几何来源、共轭稳定性和初始一枚生成元由手证解释。

* 每组反射的自身读数为二，按非对角读数非零连边均连通，且 $I\times J$ 至少两个元素。结论包括上述逆式正确，以及 $H$ 含有**每一枚**满足 $Q(Tx,y)+Q(x,Ty)=0$ 的有理线性变换 $T$。没有把交叉图连通、交叉方向非零、张满或生成李代数列入输入。

## 证明范围

[两枚小圈](./BraidSupportCross.lean)单独验算左右端共同增量及将内圈换回原弧系时的修正。[读数表](./BraidSupportTable.lean)验证余边界消失及从全零表回收共同余边界。[交叉表](./BraidSupportStencil.lean)与[连通性](./BraidSupportGraph.lean)由输入两小图推得整张图。[方向张成](./BraidSupportPair.lean)用交错型将方向和读数认同到非零常数。[共轭](./BraidSupportNormal.lean)、[括号](./BraidSupportBracket.lean)和[逐边传播](./BraidSupportLie.lean)给出所有二次乘积。[全李代数](./BraidSupportFull.lean)用任一组基及其关于交错型的对偶，直接展开任意无穷小保型算子。

工具链由 [lean-toolchain](./lean-toolchain) 固定。`python verify.py --fresh --packages <packages>` 逐个核对依赖版本，临时目录 `--trust=0 -j1 -DwarningAsError=true` 重编，核验 54 项声明所依赖的公理，检查 32 条[实际证明路径](./PATHS.txt)并作逐模块与 `leanchecker --fresh` 回放。共有 10 个证明模块、1 个审计入口和 36 条定理。主入口到 30 条辅助定理有直接或传递依赖；共同增量入口另检查左右两项。其余独立断言和全部定义仍在公理及模块审计中。
