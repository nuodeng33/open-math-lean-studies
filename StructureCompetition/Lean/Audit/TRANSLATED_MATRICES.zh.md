# 第十章　平移矩阵和共同支撑

原稿 [TRANSLATED-MATRICES.md](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/StructureCompetition/TRANSLATED-MATRICES.md) 的 SHA-256 为 `2540275308a4b54452a24c9965f23c8840dce66a3a747c3e21178327f178dac4`。入口 [TranslatedMatrices](../StructureCompetition/TranslatedMatrices.lean)，命名空间 `StructureCompetition.TranslatedMatrices`。全体 30 份源按文件名排序的 `sha256sum` 清单再取 SHA-256 得 `451d3c788ab3d6ee60bbea62accf6ff87ad42cd8ce8d7cb0db98fa1af90a768b`。

## 对象和结论

令 $n=N+1$。用 $0,\ldots,N$ 升幂坐标。[Translation](../StructureCompetition/TranslatedMatrices/Translation.lean) 定义 $T_{ji}=\binom i j t^{i-j}$ 和 $A(t)=TAT^t$。[Interpretation](../StructureCompetition/TranslatedMatrices/Interpretation.lean) 的 `polynomial_translate` 证明系数作用即 $p(X+t)$，`lower_iff` 将二次型界还原为 $A(t)+Ct^{-\kappa}I$ 充分大时半正定。每个有限和分量可取自己的常数和起点。原矩阵只假定对称。

|原稿结论|Lean 入口|量词范围|
|---|---|---|
|单个非零矩阵的式 (2)|[positive](../StructureCompetition/TranslatedMatrices/Positive.lean) 和 [positive_refined](../StructureCompetition/TranslatedMatrices/Sharper.lean)|秩 $a$，若 $\kappa>2(a-1)$ 则半正定。每个主元至少 $r$ 时可用 $\kappa+2r>2(a-1)$。|
|有限和，记总和 $H$、秩 $k$、列空间 $W$|[finite_mixture 与 mixture](../StructureCompetition/TranslatedMatrices/Mixture.lean)|共同指数 $\kappa>0$。若 $k=0$ 则各项为零。若 $\kappa>2k$ 则各项在 $W^\perp\times W^\perp$ 上为零，秩至多 $2k$。若 $\kappa>4k-2$ 则各项半正定且列空间包含于 $W$。|
|秩一和及端点|[rank_one](../StructureCompetition/TranslatedMatrices/Ray.lean)、[sharp](../StructureCompetition/TranslatedMatrices/Endpoint.lean)、[least_asymptotic](../StructureCompetition/TranslatedMatrices/Rayleigh.lean)|$k=1,\ \kappa>2$ 时，先选一个非零 $v$ 再对每项给出非负倍数。$\kappa=2$ 时 $\operatorname{diag}(-1,1)$ 与 $\operatorname{diag}(1,0)$ 的和为秩一，第一项非半正定。其平移的单位球最小值为 $(t^2-\sqrt{t^4+4})/2$，乘 $t^2$ 后趋于 $-1$。|
|一般积分|[integral_mixture 与 integral_rank_one](../StructureCompetition/TranslatedMatrices/Integral.lean)|有限正测度、矩阵逐项可积、几乎处处对称。另有可积且几乎处处非负的控制函数和共同起点，先取共同满测集再对所有较大 $t$ 及所有向量量化。上述各项结论改为几乎处处成立。|

## 关键依赖

1. 从列空间取互异首一主元，证明低阶 Pascal 行的插值矩阵可逆。移动矩阵归一化后趋于可逆矩阵，充分大时反解就能精确满足指定的有限行约束。测试向量的增长由主元数及最低主元控制。
2. 对总列空间的正交补做双线性检验。若补块非零，选行列指标之和最大的非零位置。两边分别构造消去已知主元的测试行，再消去同一反对角线上其他位置。极化、缩放和取极限迫使剩余项为零。由补块为零得到秩界，再对单个矩阵使用正性结论。
3. 对可测集及其补集分别积分，先得到两个矩阵的结论，再用逐坐标消失和可数稠密方向恢复几乎处处的断言。此处未假设能给出每个程序的逆像或连续选择。

## 核对

局部空目录重建和逐模块重放覆盖 30 份源、入口及公理文件。通过 157 个公开具名目标和 248 个常量的核对，其中 202 个为定理常量。另见[独立数学复核](TRANSLATED_MATRICES_REFEREE.zh.md)及[盲审与外部重述](TRANSLATED_MATRICES_BLIND.zh.md)。对具体程序族推导初始平移界属于后续应用。
