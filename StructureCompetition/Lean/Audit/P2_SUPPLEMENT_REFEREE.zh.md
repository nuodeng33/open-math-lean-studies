# 第八章 P2 增补九项结论的第三关数学复审

原稿取 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `StructureCompetition/SYMMETRIC.md` 导言、§1 与 §2，稳定表示对照 `STABLE-CORE.md` 定理一。核对 `StructureCompetition/Lean/StructureCompetition/Symmetric/` 中两份源文件，`Corollaries.lean` 的 SHA-256 为 `5966de2b9a9bd25720d73028efb509ab6fdb5d367a9afee505b781c645f42060`，`RawSquareAnalytic.lean` 为 `96e9aa3eac2bd89b356f4f926ec5cad47626323454147cde83e5e705f13c887e`。本次仅作模型、量词及数学论证复核，独立编译与重放另计。

**结论。** 九项结论均有充分的数学依据。有效原子、原始权重和方向、稳定核上的通用表示三个模型保持区分。解析结论沿实标量成立，即使在复 Hermitian 情形也如此。

## 有效原子的四项推论

1. `attainable_nested` 对每个 \(m\le k\) 断言实际像包含。由秩界及谱分解可得，也可直接加 \(k-m\) 个零槽。没有对各连通分支给出相同的嵌套断言。允许空槽数与零阶矩阵，极端情形像为单点。
2. `distinct_component_outputs` 取 \(2\le m\le n\)。`outputs` 在真连通分支上取像闭包，然后对得到的集合去重。满射由每个正号数均有符号字实现给出。用对角元含 \(p\) 个 \(1\)、\(m-p\) 个 \(-1\)、余下为零的矩阵检验 \(B_q\)，同时要求 \(p\le q\) 和 \(m-p\le m-q\)，恰得 \(q=p\)。因此恰 \(m+1\) 种闭输出。此数与排列前 \(2^m\) 个分支并存。下限 \(m\ge2\) 必要，\(m=1\) 时有效输入在顶点连通，按两个符号分列会重复计算。
3. `spare_pathConnected` 在 \(n\ge2,m>n\) 给路径连通。原稿先从稠密连通子集得连通，单靠稠密性不能推出路径连通。这里另用 `collapse_quotient`，把局部路径连通性从原始实参数空间传给商，再传给稳健开集。商上任意开集的路径分支之原像是原像开集若干路径分支的并，故开。此论证只用商映射，不要求该映射开。原稿指出零系数时遗忘方向可能不开放，与这里相容。
4. `stable_universal_attainment` 固定 \(n\ge2\)、任意 \(m\)、任意非空紧测试集 \(K\) 和 \(j\ge1\)。左端以 \(Q=(P\times\{0\})\cup(M\times(0,1])\) 的自然投影构造一个与 \(K,j\) 无关的表示。通用定理给此表示上的稳健菜单误差等于原表示的稳定误差，稳定核只有一个连通分支且其闭像覆盖，因而等于自适应误差。直接等式用代码当前的矩阵度量，没有一个额外的任意范数参数。特别不能由此把原有效表示自身的 \(W_R\) 与 \(W_\infty\) 等同。\(m=n\) 正是原稿中原表示存在严格差距的例子。

## 原始参数的五项解析结论

1. `contDiff_rankOne` 的坐标是 \(v_i\overline{v_j}\)，共轭是实线性连续算子。将 Hermitian 空间实线性嵌到所有矩阵坐标中，有限维左逆连续，因而坐标解析性足以推出值域内解析性。零向量无需选方向，导数为零也不破坏解析性。
2. `contDiff_rawMap` 对任意槽数和矩阵阶，实权乘以上述二次坐标再有限求和。允许负权、零权及零列。
3. `contDiff_fixedWeightMap` 把给定实权和每列的线性读取嵌入原参数，然后复合。解析性本身不保证固定权映射在零权处导数满射。
4. `raw_square_submersion_chart` 对 \(m=n\) 的每个原始稳健点 \(P\) 给出局部解析乘积图。由上游 `fderiv_raw_square_surjective_iff`、`raw_square_robust_iff`，条件等价于列独立且至多一个零权。取 \(D=df_P\)，选线性右逆 \(R\)，则
   \[
      Q\longmapsto (f(Q),(I-RD)Q),\qquad
      H\longmapsto(DH,(I-RD)H)
   \]
   的第二式是第一式在 \(P\) 的导数，逆为 \((Y,Z)\mapsto RY+Z\) 其中 \(Z\in\ker D\)。解析逆函数定理给局部逆。正向公式处处可写，双向互逆仅在相应开集内有保证。
5. `raw_square_analytic_section` 固定图中第二坐标为 \(P\) 的实际坐标，故所得截面正好通过 \(P\)。目标邻域取图目标的逆像，再与指定开分支的逆像相交，保证同一分支和精确右逆同时成立。结论只涉及该基点附近，未给全局解析选取。

**边界复算。** 在列基下令 \(D_a=\operatorname{diag}(a_i)\)。权重和列的导数写成 \(Z D_a+D_a Z^*+\operatorname{diag}(\dot a_i)\)。当仅 \(a_i=0\) 时，其余列给出除 \(ii\) 外全部 Hermitian 坐标，\(\dot a_i\) 补上该项。固定权会丢失这一项。若 \(a_i=a_j=0,\ i\ne j\)，即使改变权重也得不到非对角 \(ij\) 项。这验证了截面依赖的恰当边界，且说明此处的原始参数截面不能直接当作有效原子商上的同类截面。
