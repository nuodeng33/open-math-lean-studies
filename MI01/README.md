# MI-01：两行 Schatten 范数压缩

**状态：开放。** 本目录记录独立研究，不能作为通解提交。仅使用 Dot 环境，不借用 Work/Codex，不影响 A01 / MF-25。

## 原题与验收

[OpenProblemsInNLA MI-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-inequalities-and-norms/MI-01/README.md) 对任意两块行、任意兼容矩形复块与任意列数，要求 Schatten 压缩在 $1\le p\le2$ 为下界，在 $2\le p<\infty$ 为上界。终局证据：覆盖原题剩余开区间的严格证明，或原题假设内、具有严格不等式方向的精确反例。校验数学细节，能形式化的部分单列 Lean 核验，不将数值诊断当证明。只在独立分支留档，远端重读 SHA 和文件；不改上游主线。

## 先行结果（2026-12-15）

- [Audenaert (2007/2008)](https://arxiv.org/html/math/0702186)：原题、下界到共轭上界的对偶、秩一压缩/秩一块/每行矩阵比例等特例，以及一般上界 $p\ge4$。三行反例不能用于两行问题。
- [Zhang Part I v4](https://arxiv.org/html/2410.21961v4) Conjecture 1.14 / Theorem 1.15 是原题与较弱估计。[Part II v1](https://arxiv.org/html/2611.00459v1) 的 Thm. 1.2、1.6 不是 MI-01 的一般证明，不能按索引摘要报已解。
- [Davis 项目的书面证明和审计](https://itsdavis.com/solved-conjectures/results/audenaert-norm-compression/interval-audit/) 报告任意宽度 $1\le p\le4/3$，以及更宽指数的某些有符号梯度情形；其 [公开讨论](https://github.com/1337isnot1337/solved-conjectures/issues/213) 明列剩余障碍。此为对方公开的证明材料，不是此处 Lean 复核。
- [Ma 2026-12-05](https://doi.org/10.5281/zenodo.24859135) 被上述作者记录引用，报告覆盖 $398/299\le p\le3/2$ 及共轭上界。原稿当前尚未独立逐页复核，不能把聚合范围冒充本项目验收。以这些报告为起点，主盯 $3/2<p<2$ 和 $2<p<3$。
- 原题作者比例行、PSD 特例、对角情形和 Hanner 相关结论与我们的归约分别记账，暂不做原创性声明。

## 当前断点

- [G01：左 Gram 比例与相干度缺陷](G01-common-row-gram.md)：严格经典推导，任意 $N$、复块、全指数，但有比例假设。推广的是原文 §4.3 假设，不覆盖一般矩阵。精确演算见 `python3 -I MI01/check_g01.py`。暂无端到端 Lean。
- 下一步：保留同一矩阵与块范数表，研究把比例假设替换成不交换行边际的定量控制；反例搜索优先选择两行各含至少两个非比例左 Gram 的三列矩阵。不能把小扰动数值正确当作一般成立。
- 正梯度及两正列加有符号第三列是现有材料指出的障碍，先复核相应的支撑约简和适用指数，再判断能否用同一矩阵的极值条件。
