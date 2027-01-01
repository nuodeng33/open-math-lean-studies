# 从质心配对到谱曲线排除的 Lean 边界

本包核对 [294](./294-forty-five-pairs.md)、[295](./295-bottom-degree.md) 和 [300](./300-spectral.md) 的有限线性与算术推理。见 [统一入口](./LumenSpectral.lean)、[公理表](./LumenAudit.lean)、[重放脚本](./lumen-replay.py)、[证明项路径](./LUMEN-PATHS.txt) 及[实跑记录](./LUMEN-VERIFIED.txt)。

## 一　联合作用的四十五个和

[KSLumen.incidence](./LumenIncidence.lean) 用的是任意有理向量空间。输入 $b_j$ 的唯一可能关系为常数系数，若有四十五组两两不交的和给作若干质心的两两和，质心个数至少四十五。实际证明将每点改为 $(1,b_j)$，得到线性独立的一组，故四十五个不交对的和仍独立。[KSLumen.center_rank](./LumenCenter.lean) 更直接，若质心全体都在同一有限维子模 $C$ 内，便有 $45\le1+\dim C$。这涵盖自环与任意相同质心的多次使用。

[KSLumen.support](./LumenSupport.lean) 检验每个支撑集同时含原表及其按一对之和反射的表时，至少有 $2\cdot90-2$ 项。配合每份普通秩至少二和 Euler 预算的两张表，[KSLumen.budget](./LumenBudget.lean) 同时推出普通总秩至少九十、属至少 $3961$。几何应用时同一质心只选一份 $[N]$ 后的代表及它的原普通来源。295 说明不同质心必须使用不同来源，故可同时用来源普通秩及代表的 Euler 数，不把前者误作 $[N]$ 增倍以后的秩。

## 二　所有次数的三个可能

[KSLumen.spectral](./LumenSpectral.lean) 取三个分支作析取输入。标准分支使用上述配对和质心条件，外幂和旋量分支使用 300 的斜率不等式 $(r-14)(r-13)\le2u$、$r\ge28$ 及对应的 $u\le24mr$ 或 $u\le16lr$ 等。[KSLumen.no_wedge 和 no_spin](./LumenFlag.lean) 将后两支分别消去。用到的[增长比较](./LumenSize.lean) 只须
$\binom m5>4608m^2$ 对全部 $m\ge90$ 及 $2^{l-1}>2048l^2$ 对全部 $l\ge89$。第一式比 300 所用十六次更强。标准分支先用预算推出 $a\ge90$，再使用该范围内的两端过滤给出的质心维数界。核验的结论是三个输入分支都不相容。

Lean 4.37.1，依赖锁定见脚本。八模块单线程信任级别零重编、公理检查、从统一终端实际到其它二十条定理的证明项路径、局部内核及 leanchecker --fresh 已通过。共二十一份定理，公理仅 propext、Classical.choice、Quot.sound 的子集。八份源码及路径检查器九个哈希均已读回核对。

本包没有形式化给出这些输入的几何论证。尤其卷积群、霍奇模与有界延拓、各级次数整除、局部节点、Möbius 平均、普通秩的 Adams 规则以及从真实配对片到三种情形的归约仍是手证。也不包含原始行列式的实现或反例。
