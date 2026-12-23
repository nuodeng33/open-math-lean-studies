# 第七章　原文中的开满射、范数与两个算例

作者自检。依据 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2` 的 `StructureCompetition/INTRINSIC.md` §§1–4、`StructureCompetition/STABLE-CORE.md` §1。两个入口为 `StructureCompetition.Intrinsic.Transport` 与 `StructureCompetition.Intrinsic.PlaneGaps`。

## 开满射与有限策略

`Presentations.confined` 只要求同组任意两点可以在稳健点集中通过路径连接。取组中一点所在的路径分量即可包含整组，然后应用半代数分量的下界及稠密时的优势界。`open_presentation` 从半代数表示自动给出局部道路连通性及两端非空分量，保留开点集、稳健点集、所有 Glaeser 步与稳定核的原像等式。它证明一般开满射的稳健菜单误差只能增加，自适应误差不变。连通纤维、适当、覆盖映射三种情形分别推出整分量满射、闭输出族相等和所有稳健菜单误差相等。

`stable_menu_open_proper` 补足适当开满射下的稳定菜单相等。在稳定核这一未必局部闭的子集上直接限制映射，开性和闭性均由原像限制继承。上层连通分量是开闭集，像也是开闭集，且在下层一个连通分量内，所以整个下层分量被覆盖。由此上层和下层稳定分量输出的集合完全相同。该证明没有加入稳定核在参数空间中开或闭的假设。

`finite_quotient` 输入商拓扑和给出全部轨道的有限个连续变换。开集与闭集的饱和都是有限个原像的并，每个纤维有限，从而商映射开且适当。`passive_components` 允许被动因子为任意非空空间，每一点都有经过它的连续截面。`FiniteMenus.transport` 同时传递测试集与策略输出，保持每个菜单和自适应误差。`single_pool` 把所有输出池化后的固定误差等于原自适应误差。

`maximal_choices` 用实际闭输出集合而非标签作为指标，删除重复项和被包含项，全部有限菜单误差和自适应误差保持不变。`finite_patterns`、`hitting` 把给定阈值的可行性化为对每个实际出现的成员模式选中至少一个元素。空模式也参与，不主张枚举效率。

## 范数、扰动与两个算例

`two_sided` 用原比较定理及反向的倒数常数给出所有锥误差的双侧比例界。`stable_strict` 使用比值 \(C/c\) 在一附近的连续性，把严格差推广到足够接近的范数。`hausdorff_perturbation` 直接输入双向 Hausdorff 匹配和测试集的 Hausdorff 界，用扩展距离避免无穷距离被实数截断。输出为每个有限菜单及自适应误差至多改变 \(\eta+\delta\)，差值至多改变两倍。

`Axes.two_norms` 核对两套坐标轴的底层集合相同，在各自单位球面上计算误差。欧氏球面上丢去绝对值较小的坐标至多损失 \(1/\sqrt 2\)，两坐标相等的单位点达到下界。最大值范数下角点到两轴均为一。固定误差均为一，差值分别为 \(1-1/\sqrt 2\) 与零。

`TurningCubic.uniform_jump` 对 \(f_a(x)=x^3-ax\) 同时证明多项式性、满射性、适当性及紧目标逆像的参数一致控制。若 \(|a|\le A,\ |f_a(x)|\le B\)，则 \(|x|\le A+B+2\)。`Partition.identify` 从两两不交的连通开分割识别真实稳健分量。零扰动只有一个分量。对 \(0<a<1\)，三个分量为两转折点切出的三个开区间。用同一测试集 \(\{-1,1\}\)，自适应误差始终为零，真实 `W_R` 的固定误差从零跳至 \(1-2(\sqrt{a/3})^3>0\)。

## 复验

Windows 原生 Lean 4.37.1 严编 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false`，全部新增证明逐名检查公理并调用官方 `LeanChecker.replayFromImports` 核对精确模块名。第 111 源 `RelativeTarget` 只有四项定义，另以 `leanchecker -v` 核验。按文件名序写小写 SHA-256、两个空格、文件名和 LF。

|累计源数|本批模块|依赖闭包|具名证明|清单 SHA-256|
|---:|---:|---:|---:|---|
|110|10|145|26|`7fdb08b66d66a3a99860990551cd22367be8bc5caf84d198975139133ca6d541`|
|111|1|2|0|`69279388f95b792b24d710739415118c43561e078cac9eb688e1df3b42aeec83`|
|119|8|153|27|`a997dd5bace576348020e767388e03294e00ab0147039fb3ed315b114d0a8c54`|
