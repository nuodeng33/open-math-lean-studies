# 实投影第一批的独立复现

**第四关通过。** 本次只核对 `StructureCompetition.RealProjection` 的十六个模块，入口为 `Quantifiers`。可将实向量空间中的有限多项式符号条件做任意有限次布尔运算、对任意有限维实向量空间取全称或存在量词，结果仍由有限多项式符号描述。实量词可无界，向量量词无需逐坐标预设界或非退化性。

## 范围和定义

固定研究稿 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。对照 [MOMENT-COMPARISON `6](../../MOMENT-COMPARISON.md) 中把上确界、下确界写成实量词的步骤。这里证明的是那一步所用的实投影原理。此批尚不包含三元组的锥组合缩短、矩阵范数的半代数性、具体最坏成本函数的图、幂次上界或式 (13)。

* `IsPoly` 由实常数、实线性泛函、和与积生成。在有限维空间中，选基后每个线性泛函是坐标的一次式，反过来坐标投影本身是线性泛函。因此恰好覆盖通常的实系数多项式函数。
* `Semi P` 要求存在一组**固定的有限**多项式测试，任何符号逐项一致的两点上 `P` 等价。有限个三值符号模式中取使谓词成立的那些，再对每个模式列出等式、严格不等式的合取，便得到通常的有限布尔描述。反向可取所有原子测试的并集。此处的定义对照是数学解释，未把它另计为 Lean 等价定理。
* `Projects B` 先选有限系数测试集，后量化两个到实数的环同态。若测试的符号相同，对第一种特化下的每个实数 `a`，存在第二种特化下**一个**实数 `b` 同时保持整族 `B` 的符号。反向交换两同态。`Semi.exists_real` 正是利用同一见证来转移整个谓词，故也可由否定消去全称。`exists_span` 逐个加入生成元，`exists_vector` 在零向量平移起点取全空间有限生成集，`forall_vector` 再用否定。仅消去的空间 `F` 要求有限维，参数空间 `E` 无此限制。`project_fst` 直接给出集合像，未取闭包。
* `project_below` 先按次数上界、再按最高层个数归纳。补齐导数、去掉最高层一个元素后，新加入的低次约化式及其导数不会补回该层。检查了首项特化为零时的截短，及伪余式中仅在首项非零时消去乘幂。符号从边界到区间的传递使用导数、单调性与介值性，正负和零分别受控。单变量的 `split_polynomial` 将参数多项式函数作为系数，允许参数特化后降次。结论为有限描述的存在性，未声称可执行消元程序或连续见证选择。

## 冷构建及核验

由下列清单单独复制源文件，在空的项目输出目录逐个编译。搜索路径只含锁定的上游包、独立项目输出和 Lean 库。核对 `lake-manifest.json` 摘要、各包提交及已跟踪文件状态。Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`。设 `LEAN_NUM_THREADS=1`，逐模块用 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 构建，逐个加锁执行 `leanchecker -v`。十六个重放名与清单完全相同。结束时复核独立副本与工作树对应文件字节一致。

```bash
cd StructureCompetition/Lean/StructureCompetition/RealProjection
files=(Signs Interval Cells Boundary Transfer Reduction Specialize Guards Extension \
       Layers Projection Functions Predicates Eliminate Maps Quantifiers)
printf '%s.lean\n' "${files[@]}" | xargs sha256sum | LC_ALL=C sort -k2 | sha256sum
```

按文件名清单得 `0d83e18b4b214a93e55f96324c1434028309fb2d418f7c3a080354d549920a76`。以 `StructureCompetition/RealProjection/` 路径为前缀同算得 `5cad93d2bcdf0278a8e075d9ce43485ab3518e962815cf32d2103383be36e526`。

公共导入下 `#print axioms` 对应 121 条具名证明。逐文件行号复核时，初版行首扫描漏掉 `Signs.lean` 中两条带 `@[refl]`、`@[symm]` 的声明，按带属性的声明语法重查后 121 条均对上。另用 `import all` 枚举全部 219 个不重复常量，其中 170 条定理常量。`collectAxioms` 与 `#print axioms` 逐个相符。211 条依赖三项标准公理，5 条仅 `propext`，1 条仅 `propext` 和 `Quot.sound`，2 条无公理。

## 外部调用

另建独立模块 `Outside.lean`，只从公共入口导入。下面三对定理均在相同选项下编译、逐条验公理并重放该模块通过。六条证明都仅使用 `propext`、`Classical.choice`、`Quot.sound`。每一对分别证明半代数性和精确真值集合，前一条均独立应用消元接口。

1. 对每个正容差存在一对满足双曲线条件的实数。第二坐标随容差趋零可以无界。精确结果为闭半轴，包括端点 0。
2. 对每个二维实向量检验二次型非负。参数恰为非负实数，包含降秩情形。
3. 投影实双曲线得到去掉 0 的实直线，检验集合像没有多收极限点。

附录源码含末尾换行的 SHA-256 为 `d5ebb5e79e28789a4ab74589e7972ccc4d4035d1726e8a175730a637c1f589ba`。外部测试不计入上面十六个模块。

```lean
module
import StructureCompetition.RealProjection.Quantifiers

open StructureCompetition.RealProjection
noncomputable section
namespace Outside

def NearHyperbola (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ z : ℝ × ℝ,
    0 < z.1 ∧ z.1*z.2 = 1 ∧ z.1 < ε ∧ z.1 ≤ x+ε

theorem near_hyperbola : Semi NearHyperbola := by
  let P := fun v : (ℝ × ℝ) × (ℝ × ℝ) =>
    0 < v.2.1 ∧ v.2.1*v.2.2=1 ∧ v.2.1 < v.1.2 ∧ v.2.1 ≤ v.1.1+v.1.2
  have hp : Semi P := by
    have hx : IsPoly (fun v : (ℝ × ℝ) × (ℝ × ℝ) => v.1.1) :=
      (PMap.fst.comp PMap.fst).scalar
    have he : IsPoly (fun v : (ℝ × ℝ) × (ℝ × ℝ) => v.1.2) :=
      (PMap.snd.comp PMap.fst).scalar
    have hu : IsPoly (fun v : (ℝ × ℝ) × (ℝ × ℝ) => v.2.1) :=
      (PMap.fst.comp PMap.snd).scalar
    have hv : IsPoly (fun v : (ℝ × ℝ) × (ℝ × ℝ) => v.2.2) :=
      (PMap.snd.comp PMap.snd).scalar
    exact hu.positive.and (((hu.mul hv).eq (.const 1)).and
      ((hu.lt he).and (hu.le (hx.add he))))
  have he : IsPoly (fun v : ℝ × ℝ => v.2) := PMap.snd.scalar
  exact (he.positive.imp hp.exists_vector).forall_real

theorem near_hyperbola_iff (x : ℝ) : NearHyperbola x ↔ 0 ≤ x := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨_,hz,_,_,hu⟩ := h (-x) (by linarith)
    linarith
  intro hx ε he
  have hp : 0 < ε/2 := by positivity
  exact ⟨(ε/2,(ε/2)⁻¹),hp,mul_inv_cancel₀ hp.ne',by dsimp; linarith,by dsimp; linarith⟩

theorem positive_quadratic :
    Semi (fun a : ℝ => ∀ z : ℝ × ℝ, 0 ≤ z.1^2 + a*z.2^2) := by
  have ha : IsPoly (fun v : ℝ × (ℝ × ℝ) => v.1) := PMap.fst.scalar
  have hx : IsPoly (fun v : ℝ × (ℝ × ℝ) => v.2.1) := (PMap.fst.comp PMap.snd).scalar
  have hy : IsPoly (fun v : ℝ × (ℝ × ℝ) => v.2.2) := (PMap.snd.comp PMap.snd).scalar
  exact ((IsPoly.const 0).le ((hx.pow 2).add (ha.mul (hy.pow 2)))).forall_vector

theorem positive_quadratic_iff (a : ℝ) :
    (∀ z : ℝ × ℝ, 0 ≤ z.1^2+a*z.2^2) ↔ 0 ≤ a := by
  refine ⟨fun h => by simpa using h (0,1),fun ha z => ?_⟩
  positivity

theorem hyperbola_image :
    Semi (fun x : ℝ => x ∈ Prod.fst '' {z : ℝ × ℝ | z.1*z.2=1}) := by
  have h₁ : IsPoly (fun z : ℝ × ℝ => z.1) := PMap.fst.scalar
  have h₂ : IsPoly (fun z : ℝ × ℝ => z.2) := PMap.snd.scalar
  exact Semi.project_fst (S := {z : ℝ × ℝ | z.1*z.2=1}) ((h₁.mul h₂).eq (.const 1))

theorem hyperbola_image_iff (x : ℝ) :
    x ∈ Prod.fst '' {z : ℝ × ℝ | z.1*z.2=1} ↔ x ≠ 0 := by
  constructor
  · rintro ⟨⟨u,v⟩,hu,rfl⟩
    exact left_ne_zero_of_mul (show u*v ≠ 0 from
      (show u*v=1 from hu).trans_ne one_ne_zero)
  exact fun hx => ⟨(x,x⁻¹),mul_inv_cancel₀ hx,rfl⟩

end Outside
end
```
