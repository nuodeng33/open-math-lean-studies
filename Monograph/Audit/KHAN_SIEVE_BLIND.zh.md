# 第五章　十门起的严格上界独立复现

**第四关通过。** 对照研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [KHAN-SIEVE](../../MultiplicationBudget/general-degree/KHAN-SIEVE.md) 第 3、4 节，连同 [KhanBounds](KHAN_BOUNDS_BLIND.zh.md) 已证的十四门起情形，核对所有 \(m\ge10,\ r\ge m(m-1)\)。原稿 SHA-256 为 `f0139bb17fb60f9062f238195cbec0d2eea7ec5228e6782f44d63064677a8bf6`。独立验证使用作者冻结的 37 个 Lean 源含 `Audit` 及 `check.py`。未在作者工作区写入任何核验记录。

## 一、原始模型和整数筛

* [Budgets](../KhanSieve/Budgets.lean) 先由独立输出恢复实际有效门数。少用一门的参数上界已不够，因此剩余四档必须有 \(m\) 个增维步骤。末两门各自允许依赖全部先前空间。`ordered_clean` 先从输入中去常数并首一化，再按次数对调，保留整个扩张空间。中间次数的记录上限是被量化的变量，不要求统一限制。
* 把 \(K=m-1\)。倒数第二门若新添最大枢轴 \(M>r\)，最后两因子的次数和必须为 \(M\)。否则高行无法消去，或可删去这一步。`Closing.drop` 在前一新枢轴确为最大值时才使用。反复采用同一次数对时，`Closing.equal` 处理 \(M=r\) 的组合，`Closing.square` 处理 \(M>r,\ a=b\) 且高于 \(r\) 的枢轴只有一项的情形。`extra` 在两种情况下分别只收取 1 与 3。前者比原稿的 2 宽松。高于目标的枢轴不止一个时也没有无条件收取第二种附加费。这些取舍保留更多候选。
* `Path` 从次数集合 \(\{0,1\}\) 记录每个真实选择、重复最大约束和证明过的费用。`window` 的整式检验为 \(x^2 2^{K+e}\le (K^2+K)^2 2^{2k}\)，`window.back` 证明它沿路径向前回推。`fee_three` 与 `pair_cases` 将可存活下一步限制在四大枢轴的六种有序组合。出现降次时，`branch_pass` 用 `drop_floor`、`cross_floor` 证明被检查区间确实覆盖新枢轴。每条真实路径在 `Passed.step` 中保留的累计费下界均不超过实际已证费用。
* `final_excess` 先把剩余次数写成 \(r=K^2+K+t,\ 0\le t\le2\)。`low_ranks` 保证末门两个输入次数在四项内。`closing_possible` 从真正的末门条件得到有限布尔谓词的全部约束。`testAt` 此时枚举四行的全部有序对，`finalTest` 同时覆盖三个 \(t\)。`initial_pass` 逐一接入 6 个三门起点、4 个门数共 24 个内核检查。最后一个起点 \((4,3,2,1)\) 的初始损失只按 5 计算，原稿取 6。`Path.passed` 与 `path_contradiction` 把没有候选的问题提升到全部真实路径。
* `independent_lt` 拼接 \(m\ge14\) 的上游上界。`rational_obstruction` 返回非零有理多项式，对给定门数和次数的全部实际输出同时消失。[Closure](../KhanSieve/Closure.lean) 再由连续性得到闭包上的同一恒等式、空内部和正距离结论。对九门及其以下没有由此断言。

## 二、独立整数枚举

在 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/KhanSieveRepro` 保存研究版 `original.py` 和复算的 `independent.py`。独立程序用完整枢轴集合、前一步和累计费用，宽度优先扩张，同一状态用出现次数计权。以原稿第 3、4 节的费用及剪枝分别检查 \(m(m-1)\le r<m^2\) 共 46 组，最后存活数全为零。两程序的每项保留前缀总数也一致，表中按 \(r\) 递增列至最后一项非零计数。

|门数|首个 \(r\)|非零保留前缀数|其后零项|
|---:|---:|---|---:|
|10|90|64508，16578，2793，273，14|5|
|11|110|101396，15479，1972，100|7|
|12|132|100419，11220，815，31|8|
|13|156|40258，3312，142|10|

原稿 [khan_sieve.py](../../MultiplicationBudget/general-degree/khan_sieve.py) SHA-256 为 `ce08fdf0097d28d35df461626dceb99ff3de49cce8f5b632a9d3df9bdf1713fd`，独立 `independent.py` 为 `a2908a75827ca66292707fb71cd57ae02d3a6cd3e04201efe8ac800660f82557`，`independent.json` 为 `0547134df02ff8cac49cf940e7788399bc41bf50869a0187bdf6502aceb8e462`。上述复算核对原稿整数筛。Lean 的四行筛有自己的覆盖证明，不调用这两个程序。

## 三、清洁构建

以此前已独立核验的 `CORE=~/mf25-4371/legacy.2tg5hBeF/v3clean` 为核心。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。从空目录实际重编和重放 **123 个上游及全部 37 个本地模块**。逐项 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和 `leanchecker -v`。在独立私人副本内执行

```bash
export LEAN_NUM_THREADS=1
python3 -IB KhanSieve/check.py --core-build "$CORE" --build-dir "$PWD/checked" \
  --report "$PWD/records.json" --replay-lock "$PWD/local-replay.lock" --record >build.log 2>&1
python3 -IB cross.py
python3 -IB independent.py
python3 -IB original.py
```

两份日志多重集各为 160 项，无重复漏项。独立记录共 576 个互异常量，含 141 项源码具名证明、444 个定理常量。93 条无公理，72 条仅 `propext`，17 条用 `propext`、`Quot.sound`，394 条用三项标准公理。独立重算声明的行号、直接依赖和公理与表格一致。首次独立生成记录时尚无作者的两份结果表。2026-12-23 作者卷宗同步后，再运行 `python3 -IB cross.py`，编译及重放均核对 160 项，差集为空。另逐字节比对 Windows 工作树中的 37 个 Lean 源、`check.py`、`AUDIT.json` 和 `DECLARATIONS.tsv`，共 40 个文件完全一致。

|对象|SHA-256|
|---|---|
|37 源与 check.py 的冻结行表|`e57701d7da45619f45029bcf6c24259c7e1fb492da04e07d5ef529e56eb0f3bb`|
|同组文件的文件名到摘要映射|`43432015e69278dd90e0ec8610b140aa07b3d233ea7c3b81fba955a989020744`|
|123 个上游模块名到摘要映射|`665978e3dd1230f6f939178af42466711f9f63c0e0d8e8da375c22e5135de64b`|
|`AUDIT.json`|`e7aac5a01ae9f90bc325ebe1a5115887528d62be911c4b26c3f1d878ff6fee4c`|
|`DECLARATIONS.tsv`|`086bf7962908c15b34961f297e50a7c8b45e728b84360ea3a7c59990e6191785`|
|`records.json`|`cca28032750d8068a218a04354a7d54e2498d862f02b27dca6fc8a8c48671438`|
|`cross.py`|`49729b983c24ba3e39f31b990a716b847c6e8d313dae8829637ba33de7831db6`|

映射取按键排序的紧凑 JSON。下面 `Outside.lean` 给出四个临界档位的实际上界、同次稠密的必要条件和全部边界次数上的闭包恒等式及正距离。独立编译、公理打印和逐模块重放通过，三条定理均只用三项标准公理，文件 SHA-256 为 `830da4af9c8f18327d54339f2f9ea5b2aad60bd2bc68f4e1c69caa7f6f57cb11`。

```lean
module
import KhanSieve.Closure

open MultiplicationBudget
open AlgebraicBoundary BudgetAsymptotics.Circuit

namespace Outside

theorem four_thresholds :
    d 10 ≤ 89 ∧ d 11 ≤ 109 ∧ d 12 ≤ 131 ∧ d 13 ≤ 155 ∧
    D 10 ≤ 89 ∧ D 11 ≤ 109 ∧ D 12 ≤ 131 ∧ D 13 ≤ 155 := by
  exact ⟨Nat.le_of_lt_succ (KhanSieve.real_lt (m:=10) (by decide)),
    Nat.le_of_lt_succ (KhanSieve.real_lt (m:=11) (by decide)),
    Nat.le_of_lt_succ (KhanSieve.real_lt (m:=12) (by decide)),
    Nat.le_of_lt_succ (KhanSieve.real_lt (m:=13) (by decide)),
    Nat.le_of_lt_succ (KhanSieve.algebraic_lt (m:=10) (by decide)),
    Nat.le_of_lt_succ (KhanSieve.algebraic_lt (m:=11) (by decide)),
    Nat.le_of_lt_succ (KhanSieve.algebraic_lt (m:=12) (by decide)),
    Nat.le_of_lt_succ (KhanSieve.algebraic_lt (m:=13) (by decide))⟩

theorem dense_necessity {m r : ℕ} (h : DenseAt m r) :
    m ≤ 9 ∨ r+1 ≤ m*(m-1) := by
  rcases lt_or_ge m 10 with hm|hm
  · exact Or.inl (by omega)
  exact Or.inr (KhanSieve.noIdentity_lt hm (of_dense h))

theorem closed_boundary (m : ℕ) (hm : 10 ≤ m) :
    let r := m*(m-1)
    (∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
      ∀ x ∈ closure (exactOutputs m r), MvPolynomial.aeval x q = 0) ∧
    (∃ x : Fin (r+1) → ℝ, x (Fin.last r) ≠ 0 ∧
      ∃ ε > (0:ℝ), ∀ y ∈ exactOutputs m r, ε ≤ dist x y) :=
  ⟨KhanSieve.closed_identity hm le_rfl,KhanSieve.some_separation hm le_rfl⟩

end Outside
```
