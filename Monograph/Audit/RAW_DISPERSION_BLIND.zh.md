# 第五章　原始程序上的位移分散引理独立复现

**第四关通过。** 对照研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [SHIFT-DISPERSION](../../MultiplicationBudget/general-degree/SHIFT-DISPERSION.md) 引理、式 (1) 及 \(\gamma\) 可任意小的附加结论，SHA-256 为 `68f22593e1c0951cd2543fe93ebad6f7938b8eea0881a96eca377ff41db3ae58`。

## 原量词及加强

记 \(T=\log_2n,\ E=n^2+4n+1-r\)。固定 \(0<c<1\) 后，`uniform` 先选 \(\delta,C_0,C,\eta>0\) 和预算阈值，再量化 \(n,r\)、原始特征零域、非冗余程序、实际输出及第 0 至 \(r\) 行的代数独立性。若 \((E+n)T\le cn^2\)，给出单个正权分布，其支撑在全部
\[
  V_{\lfloor(1-\gamma)n\rfloor}\qquad (0\le\gamma\le\delta)
\]
的枢轴交集中。每个次数至少为 4。对每个整数 \(L\ge CT\) 及和的任意取值，卷积原子界 \(n^{-2-\eta}\) 同时成立。`arbitrary` 对任意给定容差 \(\varepsilon>0\) 在预算量词之前选 \(0<\gamma<\min(1,\varepsilon)\)。源定理实际允许一切 \(c<1\)，且未要求 \(y\) 在 \(r\) 以上各行必为零。限制到原始恰同次模型即可直接使用。

* `near` 将总费用条件化为 \(n^2-cn^2/T\le r\)。自然数减法截断由 \(n^2+4n+1\le E+r\) 控制，保留了费用中的 \(+n\)。`regime` 固定 \(h\ge12\)，取 \(\delta=1/h,\ C_0=32h,\ C=\mathrm{budget}(h),\ \eta=3/(4h)\)。
* 同一个程序通过 `Prefixes.route` 写成带有限次数记录的原程序。`Scale.Efficient.source` 在该给定独立点的原始枢轴上选取有限标号。`support` 取标号的实际像为支撑，用原像频率作权重。满射保证所有支撑权重严格正，`push_samples` 表明归并对每个卷积次数和每个和的质量都是恒等。故 `Scale.Law.powers` 两项估计直接转给这个分布。
* `prefix_bounds` 用 \(g=\lfloor n/h\rfloor,\ n\le2hg\) 推出 \(n-2g\le\lfloor(1-\gamma)n\rfloor\le n\)。原程序前缀嵌套，后切口沿用同一批真实非零读出。这里没有对每个新 \(\gamma\) 重选分布。

## 独立编译、重放与复用

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/RawDispersionRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，核心 `~/mf25-4371/legacy.2tg5hBeF/v3clean`。

本次从源**重新编译并逐个重放 5 个本地模块**。另有 271 项传递依赖复用DiffuseObstruction（11 项）、Pools（246 项）、SharpLimits（14 项）中已独立清洁编译并逐一重放的结果。对全部源与直接导入边重算闭包。每个复用模块的源、直接依赖摘要、编译产物及原独立复验记录均按 `PROVENANCE.json` 逐一核对。检查本地与复用模块的日志多重集，无多计和漏项。校验选项 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`，用 `leanchecker -v` 重放。重算的 `AUDIT.json`、`DECLARATIONS.tsv` 与冻结版逐字节一致。本地 12 个互异常量含 5 个源码具名证明和 12 个定理常量。12 条用三项标准公理。

同一核验链上使用空 `checked` 目录复算。若单独从全空目录重建所有依赖，用 [包内命令](../RawDispersion/README.zh.md) 即可。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify RawDispersion >build.log 2>&1
python3 -IB cross.py
python3 -IB ../chain.py seal RawDispersion
```

|对象|SHA-256|
|---|---|
|5 个 Lean 源及 check.py 的文件名到摘要映射|`8879840ef67f36079866fddf63c4a136f5bcc7a33a7e871a65b0e16822796369`|
|271 个上游模块名到摘要映射|`522002d5c1d979dcae068a891138e2955c8628d82d1520bcc150f90713db8fe0`|
|`AUDIT.json`|`f193f3787b56eed5aec47b4774cb28378309bfdf802fa79a14488ab81a46cfdf`|
|`DECLARATIONS.tsv`|`9942ab4a18464c531f46fd538503809c234af4761e2110f2e8ef797eb2d32f2e`|
|独立 `records.json`|`c792e00880d9e7287188de90809b38481d7c5316593968fe78d872112edb988f`|
|`GRAPH.json`|`7bceefa25a344a374c6e490984f91b609ed016e0ab70be1e5f6447b439bfc65f`|
|`PROVENANCE.json`|`756eadf053b2c21a6a84730bb4f923b9fad7043aaffc2ec194988eb109a3c445`|
|`cross.py`|`15b4edbbdca12b9f9cbcdeb0822fa5b6b6b1af1bced7c00f454484fce9f09493`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`ARTIFACTS.json`|`39a16e314c00e7af77c63a884f798e59fd7b5864d45cb2d89d21a4fbd1a77a52`|
|`SEALED.json`|`55edad3e03d321215fbe044fa24607187f2b1b25181efb841c3e4b2865fc67a8`|

前两项映射取按键排序的紧凑 JSON。

## 外部复用

`direct_cost` 取区间右端 \(\gamma=\delta\)，统一支撑中的每个次数直接移交给 [实权阻碍](DIFFUSE_OBSTRUCTION_BLIND.zh.md) 的 `raw_witness`。反证对全部足够大预算和任意恰同次原始独立点都严格有 \(cn^2<(E+n)T\)。这给出两包原始费用及切口量词的交叉测试。 以下 `Outside.lean` 以相同选项通过编译、公理打印及模块重放，仅用标准公理。文件 SHA-256 为 `8d6123dadc24e242a19d591c38c3867313efa4dafe9620b72db1738efc5b3ce5`。

```lean
module
import RawDispersion.Arbitrary

open MultiplicationBudget Filter Polynomial
open BudgetAsymptotics.Circuit CutRanks Variations SecondTerm DiffuseObstruction
namespace Outside

theorem direct_cost {c : ℝ} (hc : c < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (F : Type) (_ : Field F) (_ : CharZero F)
      (V : ℕ → Space F) (y : F[X]), Prefixes V n → y ∈ V n → y.natDegree = r →
      AlgebraicIndependent ℚ (fun i : Fin (r+1) => y.coeff i.val) →
      c*(n:ℝ)^2 < (((totalCost n-r:ℕ):ℝ)+n)*T n := by
  obtain ⟨δ,C₀,C,η,pδ,hδ,h₀,hC,hη,all⟩ := RawDispersion.uniform hc
  obtain ⟨N,hN⟩ := DiffuseObstruction.bounded c C₀ pδ hC.le hη
  filter_upwards [all,eventually_gt_atTop N,T_atTop.eventually_gt_atTop 0] with n h hn hp
  intro r F _ _ V y valid hit deg ind
  by_contra! paid
  obtain ⟨S,μ,prob,mass,tail,src⟩ := h r F _ _ V y valid hit ind paid
  have early : (⌊(1-δ)*n⌋₊:ℝ) ≤ (1-δ)*n :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr hδ.le) (Nat.cast_nonneg _))
  have point := raw_witness valid hit deg ind pδ early
    (fun d hd => (src δ pδ.le le_rfl d hd).2) prob (fun i => (mass i).2) h₀.le tail
  exact hn.not_ge (hN n r point
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg n)) hp.le).trans paid))

end Outside
```
