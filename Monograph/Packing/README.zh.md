# 第五章 · 分散的初始分布与高次数差值的强制重复

命名空间为 `MultiplicationBudget.Packing`。基线取研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [SHIFT-DISPERSION](../../MultiplicationBudget/general-degree/SHIFT-DISPERSION.md) 及 [PROB-PACK](../../MultiplicationBudget/general-degree/PROB-PACK.md) 式 (1)、第 2 节的可用门计数和第 5 节的秩矛盾。两稿 SHA-256 分别为 `68f22593e1c0951cd2543fe93ebad6f7938b8eea0881a96eca377ff41db3ae58` 和 `1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。上游为 [Specialization](../Specialization/README.zh.md)。

## 原始前缀上的分布

记 $T=\log_2m$，$H(m)=m^2+4m+1$。[Main](Main.lean) 的 `Scale.shift_dispersion` 对任意 $c<1$ 选定整数 $h\ge12$。对所有充分大的 $m$ 及所有 $r\ge m^2-cm^2/T$，假定实际输出上没有非零有理恒等式，取
$$
 t=\left\lceil\frac T{16h^2}\right\rceil,\quad L_0=16h^2t,\quad
 g=\left\lfloor\frac mh\right\rfloor,\quad p=m-2g,\quad k=m-g.
$$
则有可延伸的枢轴选择系统及其有效门数 $n\le m$，满足 $2(m-n)\le g$。在未改动的前缀 $p$ 的次数至少为四的枢轴上，存在有限非空均匀样本空间及标号函数 $x$。若 $\mu$ 是 $x$ 的分布，则 [Law](Law.lean) 给出
$$
 \max_z\mu(z)\le\frac{32h}m,\qquad
 \max_z\mu^{*L}(z)\le\frac1{m^2\,2^{12ht}}
 \quad(L\ge C_h t).
$$
其中 $Q=2^{16h+1}$，$C_h=8Q^4(h+1)+12\cdot16h^2$。[PowerLaw](PowerLaw.lean) 给出对 $L\ge C_h T$ 的 $m^{-2-3/(4h)}$ 界。切口与阈值都先按预算 $m$ 取整，允许 $n<m$。

## 证明分散性

[Concentration](Concentration.lean) 使用全程序的能量界。若 $I$ 中的枢轴都至少为四，且被 $y\in D$ 对应的窗口 $(y,2^B y]$ 覆盖，则任意实数 $z$ 满足
$$
 2z|I|\le H(n)-r+n+z^2|D|(B+2).
$$
[Groups](Groups.lean) 从低到高逐批选取。若不足所需批数，余部由少数窗口覆盖，与上述估计矛盾。[Regime](Regime.lean) 保证 $h$ 足够大时最终有
$$
 (H(m)-r+m)hL_0+10m^2\le h m^2 .
$$
[Sources](Sources.lean) 和 [Room](Room.lean) 据此给出大小 $g$ 的低组及 $u=(h+1)t$ 个大小 $s=\lfloor m/L_0\rfloor$ 的高组，相邻组间隔倍率严格超过 $2^{16h+3}$。

[Trial](Trial.lean) 等概率选低组或高组。前者均匀取低组元素，后者先均匀选高组再均匀选元素。[Atom](Atom.lean) 使用有限循环群上的傅里叶估计。设 $\chi$ 为特征标，$a$ 为相应高组元素减低组元素，$\delta_j$ 是第 $j$ 组中 $1-|1+\chi(a)|/2$ 的平均。对 $L\ge8Q^4u$，分布的傅里叶变换模长的 $L$ 次幂至多为各组 $\exp(-8Q^4\delta_j)$ 之积。[Kernel](Kernel.lean) 将每个因子控制为
$$
 \frac1Q+\mathbb E_a\left|\frac1Q\sum_{v=0}^{Q-1}\chi(a)^v\right|^2 .
$$
低组变换模长至多 $1/2$ 时直接用 $(3/4)^L$，否则可把上述积乘以低组变换模平方的四倍。[Spectrum](Spectrum.lean) 记录有限频率支撑。由间隔和循环群模数的选择，[KernelMean](KernelMean.lean) 证明每乘一个核，均值精确乘以 $2/Q$。[Cascade](Cascade.lean) 从低组的 $1/g$ 出发，得到原子界
$$
 (3/4)^L+\frac4g(2/Q)^u .
$$
有限群比较只需原整数相等蕴含模相等。频率分离用于计算核的均值，模数不需覆盖全部可能的 $L$ 项和。

## 终点的必要条件

[Ready](Ready.lean) 的 `Scale.enough` 给出 $[p,k)$ 内至少 $3g/4$ 个费用低于 $16hs$ 的门。`Scale.unavoidable` 对切口 $k$ 的任意可达集合 $D$、其中全部严格超过 $r$ 的子集 $A$ 和整数 $a,J$，在
$$
 a\le|A|,\qquad 2a\le g,\qquad (H(m)-r)(1+3J)<a^2
$$
下，证明 $A$ 含 $J$ 个两两不共端点、具有相同差值的有序对。差值相等用交叉加法表示，避免自然数截断减法。证明由 [Matching](Matching.lean) 的贪心匹配、[Differences](Differences.lean) 的加法能量与 Cauchy 不等式以及 [Obstruction](Obstruction.lean) 的切口比较组成。高枢轴的随机生成及首项极限由后续证明承担。

## 空目录复验

使用经 `Legacy4371/verify.py` 重建核验的核心目录 `CORE`。在仓库根目录下执行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -IB Monograph/Packing/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

[本包校验器](check.py) 先核对并从源码重建 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、29 个 ReverseBounds、22 个 Specialization、43 个 TaperedConstruction、31 个 Variations，再通过[公共校验器](../verify_package.py) 检查本包。上游 180 个模块及本包 35 个模块逐一通过 `lean --trust=0`、警告视为错误、禁用两种自动隐式参数和 `leanchecker -v` 重放。[Audit](Audit.lean) 对本包每条声明同时检查 `collectAxioms` 和 `#print axioms`。共 398 条局部声明，含 321 条定理常量及 154 条源码具名证明。336 条依赖 `Classical.choice`、`Quot.sound`、`propext`，30 条依赖 `propext`，28 条不依赖公理，4 条依赖 `Quot.sound`、`propext`。这是证明作者的复验，独立数学校核和独立盲审另计。

|对象|SHA-256|
|---|---|
|35 个 Lean 源与 check.py 的文件名到摘要映射| `236af74484f98968877f9588e6914d7dab520bd991c0c796bedfcb884d087135` |
|180 个上游模块名到摘要映射| `ad5da810fbceffac87b49e0bcccc231dc647c30133a2721706bbb9d3202d2978` |
|check.py| `ff1e4e8e1894d7556565682f7d75d448354b2ca9df4b85ac4db278389cda33bb` |
|[AUDIT.json](AUDIT.json)| `18447bb3627eb1e6e1e99cb7f08d34b235fd477ce0837c95b1d9851b0c927bcc` |
|[DECLARATIONS.tsv](DECLARATIONS.tsv)| `7da55640912d44aea037fb723d856407fcfe88bb6a2ed48c659532cdf5e058be` |
|可用 --report 复算的逐项记录| `94b34a88d0b8970342e93a16a8e1e2824d1919a1829892388f0cd00fcbf8af54` |

映射按键排序，用无空格紧凑 JSON 取摘要。Lean 4.37.1 编译器提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。
