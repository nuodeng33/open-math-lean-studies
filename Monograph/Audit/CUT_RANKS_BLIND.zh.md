# 第五章切口秩与超线性缺口的独立复现

**第四关通过。** 固定研究稿 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。入口为 `CutRanks.Asymptotic`，包内另有 `Audit`。对照 [PIVOT-GAPS](../../MultiplicationBudget/general-degree/PIVOT-GAPS.md)、[MULTICUT](../../MultiplicationBudget/general-degree/MULTICUT.md) 的开篇主命题、[ROBUST-GROWTH](../../MultiplicationBudget/general-degree/ROBUST-GROWTH.md) 第 2 节及 [ENERGY](../../MultiplicationBudget/general-degree/ENERGY.md) 的密度估计，四份 `git show` 摘要均符合 [包说明](../CutRanks/README.zh.md)。

## 数学结论

对每个固定实数 \(c<\sqrt{8/27}\)，充分大时全部 \(r\ge m^2-cm\sqrt m\) 的同次真实输出均满足非零有理多项式关系。存在关系式的量词在 \(m,r\) 之后，在全体输出之前。允许少于 \(m\) 个有效门、中间乘积高于目标及随后的抵消。`independent_bound` 甚至对任意上限参数 \(b\) 和独立域点统一。无上限原模型通过自动上限 \(2^m\) 接入。`real_liminf`、`algebraic_liminf` 对扩展实下极限分别给出同一常数的下界，外部测试另把两者排成有序链。

* 取 \(n=k+\ell\) 个有效门。逐系数导子由代数独立和特征零扩张提供。将后 \(\ell\) 门向切口传回，乘积法则每步多两个乘子，展开系数的导数项落入有限维余项，累计至多 \(\ell^2\) 个方向。再限制导子在前缀记录域上为零，恢复原导子空间时把被限制的生成元数计入余项。`history_cut` 中的 \(V,U,E\) 与节省 \(c_0\) 同时满足
  \[
  K[X]_{\le r}\subseteq VU+E,\quad
  \dim V\le k+2,\quad \dim U\le 2\ell+1,\quad
  \dim E+c_0\le k^2+3k+\ell^2.
  \]
* 记 \(H(n)=n^2+4n+1\)。`Cut.high` 控制两组枢轴不同高和的数量。`Cut.independence` 对 \(V\) 中任意 \(s\) 个至 \(r\) 次移位独立的向量成立。令 \(S\) 为其张成、\(L=SU\cap K[X]_{\le r}\)，切口余维给 \(\dim L\ge r+c_0+s(2\ell+1)-H(n)\)。乘法在 \(S\otimes L\) 上单射，像在 \(S^2U\)，故 \(s\dim L\le\binom{s+1}2(2\ell+1)\)。这就给出 \((2\ell+1)s+2(r+c_0)\le2H(n)+(2\ell+1)\)。这条估计没有把下游乘子假定成独立，也不需要除以可能为零的支集大小。
* 取枢轴中的极大 \(r\) 分离子集 \(A\)。首项次数间距严格大于 \(r\)，可取 \(s=|A|\)。覆盖半径则允许等于 \(r\)。同一前缀账本的对数密度有质量至少 \(k-2\)，平方积分至多 \(c_0+k\)。低端用 \(16m^3\) 的对数宽度，高端按正中心分别覆盖。窗口可以重叠，积分时使用总宽度上界。设 \(B=2+2\log_2((m+1)/m)\)。若 \(u\ge0,\ 2u^2B\le2\ell+1\)，合并两式即同时消去 \(c_0\) 与 \(|A|\)。
* `single_cut` 取 \(\ell=\lceil m/3\rceil\)，另处理 \(n<\ell\)。在 \(2u\le m,\ 2u^2 B\le2m/3\) 下得到
  \[
  2u(2m/3-3)+r\le H(m)+m+\tfrac12+u^2\log_2(16m^3).
  \]
  取 \(u=\alpha\sqrt m,\ \alpha>0,\ 6\alpha^2<1\) 时约束最终成立。除以 \(m\sqrt m\) 后余项趋零，\(4\alpha/3\) 逼近 \(4/(3\sqrt6)=\sqrt{8/27}\)。两篇原稿中的 \(1/\sqrt{12}\) 和 \(\sqrt2/3\) 作为较弱常数随之成立。此处使用单切口与能量联合证明，未复现原稿多切口森林的逐步论证，也未在此推出 ROBUST-GROWTH 的 \(m^2/\log m\) 级量化结论。

## 复现与计数

在独立空输出目录中，复用已核验的 `Legacy4371` 核心，单线程运行

```bash
export LEAN_NUM_THREADS=1
python3 -IB CutRanks/check.py --core-build "$CORE" --build-dir "$PWD/checked" \
  --report "$PWD/records.json" --replay-lock "$PWD/local-replay.lock"
```

使用 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36` 与 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，`--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`。全部 128 项的编译和 `leanchecker -v` 重放模块名多重集相同。含 11 个 `Connections`、24 个 `BudgetAsymptotics`、43 个 `TaperedConstruction`、29 个 `ReverseBounds` 和本包 21 项。复查冻结源字节，具名证明行号、公理及直接依赖。全包 213 个互异常量，含 168 条定理常量和 91 条源码具名证明。`collectAxioms` 与打印一致。204 项仅三项标准公理，6 项仅 `propext`，2 项仅 `propext` 与 `Quot.sound`，1 项无公理。

|对象|SHA-256|
|---|---|
|21 个 Lean 源与校验器的文件名到摘要映射|`9bfb788a7fe3e2902a2ec8d04875099ccf213c26c64fa5cc8c1e75e78b85bce2`|
|107 个上游模块名到摘要映射|`fc1ccc54b6c8245aa36c8d9aad2f3c4cb0f274f85a446c8e458ff9a01278ff8b`|
|`AUDIT.json`|`452dd21717ea1a9c8e3b3517fb08852871c492b4f49db127b635d9d814a1cc0e`|
|`DECLARATIONS.tsv`|`4ba6c19b76806c47a9aa7384f05f3dd05d4219684ceab462e7ed111103ff3db1`|
|独立生成逐常量记录|`efe5aaee835f2032642864b7b0d17bdd8a658ad6ed28b165a5c92da458354645`|

映射按键排序，用紧凑 JSON 散列。独立外部 `Outside.lean` 摘要为 `d26c58c96d7b9cced00b033bcb7b03aaefe1fedc457c3e6d6e4f27926370d2eb`。下列两条均按相同选项编译并单独重放，公理仅 `propext`、`Classical.choice`、`Quot.sound`。第二条特取 \(27/50\)，严格介于原多切口常数与新常数之间。

```lean
module
import CutRanks.Asymptotic

open Filter MultiplicationBudget MultiplicationBudget.CutRanks
open AlgebraicBoundary ReverseBounds
noncomputable section
namespace Outside

theorem ordered_limits :
    (Real.sqrt (8/27) : EReal) ≤ liminf (relativeLoss D) atTop ∧
    liminf (relativeLoss D) atTop ≤ liminf (relativeLoss d) atTop := by
  refine ⟨algebraic_liminf,liminf_le_liminf (Eventually.of_forall (fun m => ?_))⟩
  have h : (d m:ℝ) ≤ D m := by exact_mod_cast d_le_D m
  rw [relativeLoss,relativeLoss,EReal.coe_le_coe_iff]
  exact div_le_div_of_nonneg_right (sub_le_sub_left h _) (by positivity)

theorem explicit_cut :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, (m:ℝ)^2-(27/50:ℝ)*m*Real.sqrt m ≤ r →
      ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
        ∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0 := by
  apply obstruction
  exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

end Outside
end
```
