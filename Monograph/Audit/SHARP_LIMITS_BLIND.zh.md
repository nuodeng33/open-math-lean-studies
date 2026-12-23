# 第五章　一般乘法预算精确首项的独立复现

**第四关通过。** 对照研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [PROB-PACK](../../MultiplicationBudget/general-degree/PROB-PACK.md) 第 6 节。原稿 SHA-256 为 `1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。复核范围含第 2 至 5 节在首项论证中所需的具体抽样方案及其上游。任意给定的实权分布命题另验。

## 首项和预算量词

记 \(T=\log_2 m\)。[Obstruction](../SharpLimits/Obstruction.lean) 的 `identity` 对**每个实数** \(c<1\) 先选预算阈值，随后对每个足够大的 \(m\) 及每个 \(r\ge m^2-cm^2/T\) 给出一个非零有理系数多项式。该多项式可随 \(m,r\) 变化，在全部同次原始输出上消失。量词没有对中间乘积的次数或抵消另加限制。`sharp_obstruction` 只在反设 `NoIdentity` 下用有效门数 \(n\le m\) 推出 \(r\le m^2+4m+1\)，因此过大的 \(r\) 也已包含。

* `regime` 先依 \(c\) 固定 \(h\ge12\)。`initial_depth` 固定 \(j>0\)，满足 \(2^j\ge256\,\mathrm{budget}(h)\)，再由 `narrow` 选 \(R\ge8\) 使 \(((1+4/R)^3)^{2^j}\le2\)。\(t=\lceil T/(16h^2)\rceil\) 和 \(q=\lfloor\log_2\lfloor t/128\rfloor\rfloor\) 随预算增长。\(128\cdot2^q\le t<256\cdot2^q\) 同时提供卷积深度及比较因子余量。
* 取 \(z=\lfloor m/(32h\cdot512R^j4^q)\rfloor\)、\(a=3^qz\)、初宽 \(S=512R^j4^qz\)。`Seeds` 保证 \(z\ge 2^{10h^2t}\cdot 2^{j+q+1}\cdot8(4h+1)R>0\)。初始段每层宽度除以 \(R\)，后 \(q\) 层逐层乘 \(3/4\) 保持整数，到达 \(512a\)。`Widths`、`Margins` 同时核验总门数 \(4S\)、可接受门费用、深度、\(2a\le\lfloor m/h\rfloor\)，以及
  \[
     (m^2+4m+1-r)\big(1+3(4h+1)\big)<a^2 .
  \]
  这里利用几何级数宽度的余量，有限层数和取整误差均已计入。
* 普通层结束的逐点比较因子 \(b\) 满足 \(32b\le64^{2^q}\)。末两层宽度为 \(32a,2a\)，各取接受因子 8。`cost_end` 从 \(8\cdot8^2 b^4\le2^{24\cdot2^q}\) 得最终可取 \(C=2^t\)。`Mass` 与 `Tail` 将低终点和同差匹配两项各压到 \(1/4\) 以下或相等，后者使用 \(H=4h\) 次比较和 \(\rho=1/(m^2 2^{12ht})\)。`Resources.valid` 交给 [Pools](POOLS_BLIND.zh.md) 的是同一套参数，`Resources.block` 所需的严格小于 1 有余量。
* `not_dense` 用真实同次稠密推出无有理恒等式。`sharp_deficit` 对最大代数次数 \(D(m)\) 应用障碍，结合真实下构造，故逐点满足 \(d(m)\le a(m)\le D(m)\) 的任何自然数序列均有 \((m^2-a(m))T/m^2\to1\)。`real_limit` 和 `algebraic_limit` 给出两端点，`gap_small` 得 \(D(m)-d(m)=o(m^2/T)\)。这些结论未确定次项。

## 独立编译、重放与复用

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/SharpLimitsRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，核心 `~/mf25-4371/legacy.2tg5hBeF/v3clean`。

本次从源**重新编译并逐个重放 15 个本地模块**。另有 246 项传递依赖复用 [Pools](POOLS_BLIND.zh.md) 中已独立清洁编译并逐一重放的结果。对全部源与直接导入边重算闭包。每个复用模块的源、直接依赖摘要、编译产物及原独立复验记录均按 `PROVENANCE.json` 逐一核对。检查本地与复用模块的日志多重集，无多计和漏项。校验选项 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`，用 `leanchecker -v` 重放。重算的 `AUDIT.json`、`DECLARATIONS.tsv` 与冻结版逐字节一致。本地 168 个互异常量含 59 个源码具名证明和 139 个定理常量。7 条无公理，23 条仅用 `propext`，138 条用三项标准公理。

同一核验链上使用空 `checked` 目录复算。若单独从全空目录重建所有依赖，用 [包内命令](../SharpLimits/README.zh.md) 即可。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify SharpLimits >build.log 2>&1
python3 -IB cross.py
python3 -IB ../chain.py seal SharpLimits
```

|对象|SHA-256|
|---|---|
|15 个 Lean 源及 check.py 的文件名到摘要映射|`0164a3abedb54609be670867b532765bc37888e9df702abbdab9170520464ccf`|
|246 个上游模块名到摘要映射|`3edbaca0585cafdfb709dbc8b0f5b5f3dbb5ee48e22989ed98b31611ed08096a`|
|`AUDIT.json`|`0f27a27346d224d25c67de7b73dc6bf0a455b824ff3980b985c816a7b87198d3`|
|`DECLARATIONS.tsv`|`0fce69422c159e7ea28c275a9a39c9192823c9e6d7377dca556a595eb3130302`|
|独立 `records.json`|`ef811a2d130d30c579a14e3ee7dc13d3f1616a764b77c2fedfd8cbe898cf8e22`|
|`GRAPH.json`|`83c8b0945616fd0156bff534d78012ed8c79401bf22c7239785846ae4e3763ac`|
|`PROVENANCE.json`|`bc6d25f58ddc889f754153d827c900982cba18d12744d392804f7d27b1b8510e`|
|`cross.py`|`229d52b4753d4748a1d0bc4538fa6a71fd695b94fc70a0b7c8a16dd534628bc1`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`ARTIFACTS.json`|`245f56ce2e4a259f1def186134d3c129531644bfed5b4bee42046bfcaa5b7fe6`|
|`SEALED.json`|`86be958bb6501b8140db74f627f1e2e7ef86bf7605269ab5359b4543e9c7feca`|

前两项映射取按键排序的紧凑 JSON。

## 外部复用

`sandwich` 先固定同一个预算阈值，再同时夹住区间 \([d(m),D(m)]\) 内全部整数的标准化亏量，严格落在 \(99/100\) 与 \(101/100\) 之间。`near_top` 对同一 \(m,r\) 同时提取实非稠密结论与非零有理恒等式。 以下 `Outside.lean` 以相同选项通过编译、公理打印及模块重放，仅用标准公理。文件 SHA-256 为 `aabea25edc0e836ba4c2eee3b85e4bd58676895f1048ac272142bd211ea54fdf`。

```lean
module
import SharpLimits.Main

open MultiplicationBudget Filter Topology
open CutRanks Variations AlgebraicBoundary SecondTerm SharpLimits
namespace Outside

theorem sandwich :
    ∀ᶠ m : ℕ in atTop, ∀ a : ℕ, d m ≤ a → a ≤ D m →
      (99:ℝ)/100 < ((m:ℝ)^2-a)*T m/(m:ℝ)^2 ∧
      ((m:ℝ)^2-a)*T m/(m:ℝ)^2 < (101:ℝ)/100 := by
  filter_upwards [(tendsto_order.mp algebraic_limit).1 (99/100) (by norm_num),
    (tendsto_order.mp real_limit).2 (101/100) (by norm_num),
    T_atTop.eventually_gt_atTop 0] with m hl hu hp
  intro a hd hD
  have le (i j : ℕ) (h : i ≤ j) :
      ((m:ℝ)^2-j)*T m/(m:ℝ)^2 ≤ ((m:ℝ)^2-i)*T m/(m:ℝ)^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hp.le
    exact sub_le_sub_left (by exact_mod_cast h) _
  exact ⟨lt_of_lt_of_le hl (le a _ hD), (le _ a hd).trans_lt hu⟩

theorem near_top :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ,
      (m:ℝ)^2-(99:ℝ)/100*(m:ℝ)^2/T m ≤ r →
      ¬ DenseAt m r ∧ ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
        ∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0 := by
  have h : (99:ℝ)/100 < 1 := by norm_num
  filter_upwards [not_dense h, SharpLimits.identity h] with m n q
  exact fun r hr => ⟨n r hr, q r hr⟩

end Outside
```
