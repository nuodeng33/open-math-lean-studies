# 第五章 · 全长分段的整数估计与真实乘法门

本包证明两个不同层次的结果。一是 [SEGMENT-TRANSFER](../../MultiplicationBudget/general-degree/SEGMENT-TRANSFER.md) 给定整数排布的数值长度 \(R(m)\) 本身满足二项展开，并有比 \(0.61\) 严格更大的三阶下界。二是在原始实模型中，用受次数限制的真实乘积给出无条件下界
\[
  \left(\left\lfloor\frac m2\right\rfloor+1\right)
  \left(\left\lfloor\frac {m+1}2\right\rfloor+1\right)
    \le d(m)\le D(m).
\]
对左端及以下每个实目标，本包给出完整的精确覆盖。

**范围。** 第一项数值结果尚未把 \(R(m)\) 实现为预算 \(m\) 下的同次系数覆盖。把两项结论连到一起所需的具体电路和秩验证，是 [Main](Main.lean) 中 `Wired` 明示的义务。本包不宣称已证明 \(m^2-d(m)\) 的二项展开、其三阶界、反向次数障碍，或 \(D(m)-d(m)\) 的间隙界。未把数值下界登记成真实次数下界。

## 一、数值长度

源码的 `SecondTerm.T` 与 `SecondTerm.V` 沿用 [Connections.SecondTerm](../Legacy4371/Connections/SecondTerm.lean)，即 \(t=\log_2m\)、\(v=\log_2t\)。`Segment.level` 是原稿的 \(T=\lfloor t\rfloor\)。设 \(D\) 为排布的相位，\(q=2^{\lceil4\log_2T\rceil}\)，\(r\) 为层数。原稿中的 \(D\) 与实模型的代数边界 \(D(m)\) 作用域不同，源码称相位为 `phase`。

- [Phase](Phase.lean)、[Profiles](Profiles.lean)、[Selection](Selection.lean) 对 [TRANSFER-FRONT 的八行表](../../MultiplicationBudget/general-degree/TRANSFER-FRONT.md#L50-L76) 依序取第一条可用的行，区间开左闭右，恰好覆盖 \(2/9<D\le4/9\)。对当前行的七个宽度 \(w_i\) 和度数上界 \(d_6\) 记
\[
   h(D)=1-\log_2 D-\sum_i(1-64Dw_i/d_6)^2 .
\]
令 \(l\) 为该行的左端点，选较小正整数 \(a,b\) 满足 \(2^a l^b\le1\)。利用 \(\ln 2\ge 2/3\) 与 \(\ln x\le x-1\)，在 \(D\ge l\) 上有
\[
   -\log_2 D \ge a/b-\tfrac32(D/l-1).
\]
代入后得到凹二次下界，只需检验两端。八个整数对及十六次有理比较都由 Lean 证明，得到统一下界 \(613/1000\)。这个检验不需要估算二阶导数或清除上万个指数。
- [Moments](Moments.lean)、[Dyadic](Dyadic.lean)、[Limits](Limits.lean)、[Rounded](Rounded.lean) 处理二进制上取整、相位恒等式和 \(J/S\) 的向下取整。\(S=2q^6\)，七宽之和至多 43，故平方亏损额外增加至多 \(86/S\)。
- [Units](Units.lean)、[Cost](Cost.lean)、[Reciprocal](Reciprocal.lean)、[Signal](Signal.lean)、[Asymptotic](Asymptotic.lean) 保留整数副本数 \(M\) 的舍入损失。用 `phase_tracking` 和 `remainder_sub_signal_zero` 证明未补齐的数值长度 \(B\) 满足 \(m^2/(m^2-B)-t-v=h(D)+o(1)\)。所有涉及正分母的估计都限定在满足相应条件的充分大预算上。
- [Counts](Counts.lean)、[Lengths](Lengths.lean) 将上述实数公式还原到实际的自然数计数。逐行核验模板的长度 \(L_*\) 和全部 \(\lambda_j\)。每个后续层的宽度贡献用 \((n+a)^2-n^2=a(2n+a)\) 望远镜求和。`actual_count` 用加法表达消去的平方和，`width_capacity` 先证 \(uM_0\le a\)，从而自然数减法没有隐藏截断。
- [Capacity](Capacity.lean)、[Room](Room.lean)、[Placement](Placement.lean)、[Loss](Loss.lean) 保留行长和末尾区间的两次上取整。`Room.beta_mul` 检验 \(b_r=\beta q\)，`Room.placement_loss` 给出 \(0\le R-B\) 及 \((R-B)q\le9m^2\)。这里只计算所需长度，未声称每个小块都能按指定跳距放入各行。
- [Degree](Degree.lean) 给出 \(R<m^2\) 以及
\[
  0\le\frac{m^2}{m^2-R}-\frac{m^2}{m^2-B}\le\frac{1152}{t^2}.
\]
[Segment](Segment.lean) 的 `degree_liminf_strong`、`degree_liminf`、`fractional`、`two_term` 得到
\[
 \liminf_{m\to\infty}\left(\frac{m^2}{m^2-R}-t-v\right)
       \ge\frac{613}{1000}>\frac{61}{100},
\quad m^2-R=\frac{m^2}{t+v}+O\!\left(\frac{m^2}{t^2}\right)
          =\frac{m^2}{t}-\frac{m^2v}{t^2}+O\!\left(\frac{m^2}{t^2}\right).
\]
使用的是原稿的整个 \(R\)，含自由链、模板链、后续层、行内余量和顶部补齐。

## 二、原门及极限处的秩

[Gates](Gates.lean) 的 `Capped` 在 [Computes](../Legacy4371/MatrixCertificates/MultiplicationDegree.lean#L17-L24) 上逐门增加原始乘积次数上界，`Capped.computes` 可以遗忘该上界。`Schedule` 允许在符号系数环上组合普通门和校正门。校正门必须已经拥有 \(A,D,AD,F,G\)，并检查相减前的乘积次数。恒等式
\[
 (A+\varepsilon G)(D+\varepsilon F)=AD+\varepsilon(AF+DG+\varepsilon FG)
\]
在参数为零时仍成立。`Schedule.specialize` 在任意使 \(\varepsilon\) 非零的域特化下，每步只消耗一门真实乘积。除以非零参数仅用于最终读出线性组合。

[Differential](Differential.lean) 用多项式归纳验证控制量的严格导数，矩阵项就是相应的一次项系数。[LocalImage](LocalImage.lean) 的 `Full` 只允许变形坐标的增量为零，其余控制可多于输出。加入变形参数本身作为额外输出后，增广导数满射。由局部开映射定理，存在同一个正的变形参数，对所有充分小的系数向量可实现。将任意向量 \(y\) 缩放为 \(\delta y/(1+\|y\|^2)\)，再在最后的线性读出反向缩放，即可到达所有目标。

[Exact](Exact.lean) 的 `Regular.realize` 把同一变形参数、对应权重、实际输出多项式和有次数界的程序放在同一个结论中。选取的中心输出为零，适用于先减去基值、最高系数也可由保留单项式控制的情形。`Through.exact` 从完整系数向量重建实多项式，`Through.le_boundary` 接到原来的 \(d(m),D(m)\)。未额外声称逆映射有全局解析选择。

[Horner](Horner.lean) 与 [Quadratic](Quadratic.lean) 给出独立的无条件实例。先以 \(k-1\) 门准备到 \(X^k\)，按 \(X^k\) 分块做 \(l-1\) 次乘法。次数 \(lk\) 的最高项也能保留。\(k,l\) 取上述相邻整数时给出 `quadratic_through`、`quadratic_lower` 和 `quadratic_scale`。对 \(m=0\) 也能得到输入空间内的全部目标。此实例验证整个实际门接口，但尚未达到分段构造的渐近系数。

## 三、重建

依赖 [公共检查程序](../verify_package.py)、`Legacy4371` 核心，以及 `Connections.SecondTerm`。后者的 SHA-256 为 `112ca74c6c8029f939c0f16aade4fb4648beecd2ca9d2e8e6ae365fb5888d186`。包内 [check.py](check.py) 单独核查其既有清单，从源码编译该模块并重放，再核验本包。使用已由 `Legacy4371/verify.py` 核验的核心目录 `CORE`，在仓库根目录运行

```bash
d=$(mktemp -d)
export LEAN_NUM_THREADS=1
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
python3 -B Monograph/BudgetAsymptotics/check.py --core-build "$CORE" \
  --build-dir "$d/checked" --report "$d/records.json" --replay-lock "$MF25_REPLAY_LOCK"
```

重建仅比对冻结清单。`--record` 只在生成本包初版清单时使用。严格编译使用 `--trust=0`、警告视为错误并关闭两种自动隐式参数，每个模块按导入单独重放。审计逐声明核对 `#print axioms` 与收集的公理。公理限于 `propext`、`Classical.choice`、`Quot.sound` 的子集。

本次空目录构建与逐模块重放通过，含本地 28 个 Lean 模块及额外重建的上游 `Connections.SecondTerm`。本地 454 条声明含 320 个 theorem 条目和 143 条具名证明。368 条声明依赖三项标准公理，65 条仅依赖 `propext`，21 条无公理依赖。根据声明位置及直接依赖重新形成的具名证明表与 [DECLARATIONS.tsv](DECLARATIONS.tsv) 完全一致。完整依赖和编译器版本见 [AUDIT.json](AUDIT.json)。

| 对象 | SHA-256 |
|---|---|
| `SEGMENT-TRANSFER.md` | `78d1991283ff8a235700ac43bdd63277b42562011eae92924710ad8674939e14` |
| `TRANSFER-FRONT.md` | `d576f6318191fd6322b6838829ca66fefae03131c9d44a1ec714cf150101ba24` |
| `segment_transfer.py` | `5e1a083c111c40dd3aa65a30833efe7c493e1d9a63b3b62a559b3f66dc210150` |
| 28 个 Lean 和 `check.py` 的文件名到摘要的映射，排序紧凑 JSON | `874d8b07e2ed067b6d26176316efbed7f277d428255751f7bd063628650c86a5` |
| `AUDIT.json` | `f4b037016bde09949385eb3cda396c749dee70e83196dc6fe1ec9a56bec0c5ab` |
| `DECLARATIONS.tsv` | `9aef480560f8c6244d167ffd84b4e7d1cb8487d6ae038f1ffeafa0e55a60439b` |
| 可由 `--report` 重建的逐项依赖记录 | `9a973317703c1cfcaf0570f5ff1ba00dc1671a43df63023d35fb857693691aca` |
