# 一元取值和两次精确秩的 Lean 核验范围

本批使用 Lean 4.37.1，固定 mathlib 版本。七个本地模块在空目录以 `--trust=0 -j1 -DwarningAsError=true` 重编，检查二十三项声明的公理与二十三条证明项引用路径，本地模块回放及 `leanchecker --fresh PencilAudit` 均通过。只出现标准三项公理中的子集。

## 一　从整数指标到 Laurent 商内不消失

[第 146 份](./146-univariate-volume.md)的三元 Laurent 取值在[递推](./PencilLaurent.lean)、[参数](./PencilWitness.lean)与[商空间](./PencilQuotient.lean)中核验。从任意整数指标的正负向递推起步，证明所需参数均非整数极点，验证线性关系与两份导数关系，以及二十一个特征值的同余标号互异。

最后的 `KSPencil.survives` 使用以 $\mathbb Z^3$ 为下标的有理有限支撑向量。实际证得常数基向量不在单纯形关系和两种扭导数关系的**全部**有理线性张成中，未将指数预先截断到有限盒。到复系数由标量扩张保单射，和由有限 étale 迹将此关系用于双平面，仍为数学手证。

## 二　两份具体的模素数表

[通用行独立性](./PencilRank.lean)从逐项右逆检验推出任意线性关系中每个系数被模数整除。[铅笔插值](./PencilGrid.lean)从第 147 份的两条幺首关系式递归取标准单项式，得到三十张行，对模五的右逆核验。其终止性按两个指数和证明，无试探深度。另一份[切线形变](./PencilTangent.lean)在 Lean 内由第 153 份五个实际六次字、三种偏导、四次与三次全部单项式生成五十五行，再核对模七右逆。两次有限等式均以 `decide +kernel` 核验，未把外部程序的消元结果作为公理。几何的光滑开性、模素数到特征零的换底、消失圈推论以及周期映射识别均不在此包内。

[声明清单](./PencilAudit.lean) · [只读检查器](./PENCIL-PATHS.txt) · [复跑脚本](./pencil-replay.py) · [实际记录](./PENCIL-VERIFIED.txt)

```text
python pencil-replay.py --packages <.lake/packages>
```

依赖包沿用所给提交的预编译产物。独立 Python 小程序仍可单独运行 [adjoint-grid.py](./adjoint-grid.py) 与 [tangent-rank.py](./tangent-rank.py)。
