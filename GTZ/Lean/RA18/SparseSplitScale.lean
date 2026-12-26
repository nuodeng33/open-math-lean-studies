module

public import RA18.SparseSplitForm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! A minimum cannot have an uncovered label. If every selection using
it has a strict loss or an undetected witness, scaling this row reduces
the budget while preserving the covariance. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset Filter Topology
variable {ι : Type} [Fintype ι] {r : ℕ}
  {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {S : Finset ι}

/-- A loss that survives some increase in the indicated row. -/
def Protected (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (S : Finset ι) (i : ι) : Prop :=
  ∃ x : Fin r → ℝ, x ≠ 0 ∧ gap A w S x ≤ 0 ∧
    (gap A w S x < 0 ∨ i ∉ S ∨ (A *ᵥ x) i = 0)

theorem negative_protected {x : Fin r → ℝ} (h : gap A w S x < 0) (i : ι) :
    Protected A w S i :=
  ⟨x,fun hx => h.ne (by rw [hx,gap_zero]),h.le,Or.inl h⟩

theorem small_positive : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin

theorem negative_near {f : ℝ → ℝ} (hc : Continuous f) (h : f 0 < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), f s < 0 :=
  (hc.continuousAt.continuousWithinAt.eventually (gt_mem_nhds h))

private def grow [DecidableEq ι] (i : ι) (s : ℝ) (j : ι) :=
  if j = i then 1+s else 1

private def enlarged [DecidableEq ι] (A : Matrix ι (Fin r) ℝ) (i : ι) (s : ℝ) :=
  Matrix.of fun j k => grow i s j * A j k

private def reduced [DecidableEq ι] (w : ι → ℝ) (i : ι) (s : ℝ) (j : ι) :=
  w j / (grow i s j)^2

omit [Fintype ι] in
private theorem grow_pos [DecidableEq ι] (i j : ι) {s : ℝ} (hs : 0 < s) :
    0 < grow i s j := by unfold grow;split <;> positivity

omit [Fintype ι] in
private theorem row_enlarged [DecidableEq ι] (A : Matrix ι (Fin r) ℝ) (i : ι)
    (s : ℝ) (x : Fin r → ℝ) (j : ι) :
    (enlarged A i s *ᵥ x) j = grow i s j * (A *ᵥ x) j := by
  simp only [mulVec,dotProduct,enlarged,of_apply,mul_assoc,mul_sum]

private theorem scaled_gap [DecidableEq ι] (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ)
    (i : ι) (S : Finset ι) {s : ℝ} (hs : 0 < s) (x : Fin r → ℝ) :
    gap (enlarged A i s) (reduced w i s) S x =
      gap A w S x + if i ∈ S then ((1+s)^2-1)*((A *ᵥ x) i)^2 else 0 := by
  have he : cost (enlarged A i s) (reduced w i s) x = cost A w x := by
    refine sum_congr rfl fun j _ => ?_
    rw [row_enlarged,mul_pow,reduced,← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 (grow_pos i j hs).ne')]
  have hf (j) : ((enlarged A i s *ᵥ x) j)^2 = ((A *ᵥ x) j)^2 +
      if j = i then ((1+s)^2-1)*((A *ᵥ x) i)^2 else 0 := by
    rw [row_enlarged,grow]
    split
    · subst j;ring
    simp
  rw [gap,gap,he]
  simp_rw [hf]
  rw [sum_add_distrib,sum_ite_eq']
  ring

theorem not_minimum_of_protected (hm : Minimum A w) (i : ι)
    (h : ∀ S : Finset ι, S.card = r → Protected A w S i) : False := by
  classical
  have hs : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), Obstructed (enlarged A i s) (reduced w i s) := by
    unfold Obstructed
    rw [Filter.eventually_all]
    intro S
    by_cases hS : S.card = r
    · obtain ⟨x,hx,hl,hq⟩ := h S hS
      let f := fun s : ℝ => gap A w S x +
        if i ∈ S then ((1+s)^2-1)*((A *ᵥ x) i)^2 else 0
      have hf : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), f s ≤ 0 := by
        rcases hq with hq|hq|hq
        · have hc : Continuous f := by
            unfold f
            by_cases hi : i ∈ S <;> simp only [hi,↓reduceIte] <;> fun_prop
          exact (negative_near hc (by simpa [f] using hq)).mono fun _ hk => hk.le
        · exact Eventually.of_forall fun _ => by simpa only [f,hq,↓reduceIte,add_zero] using hl
        exact Eventually.of_forall fun _ => by simpa [f,hq] using hl
      filter_upwards [hf,small_positive] with s hle hpos _
      exact ⟨x,hx,by rw [scaled_gap A w i S hpos]; exact hle⟩
    exact Eventually.of_forall fun _ h' => (hS h').elim
  obtain ⟨s,ho,hp⟩ := (hs.and small_positive).exists
  have hi : Function.Injective (enlarged A i s).mulVec := by
    intro x y he
    refine hm.full (funext fun j => ?_)
    have ht := congrFun he j
    rw [row_enlarged,row_enlarged] at ht
    exact mul_left_cancel₀ (grow_pos i j hp).ne' ht
  have hy := hm.least _ _ hi (fun j => div_pos (hm.pos j) (pow_pos (grow_pos i j hp) _)) ho
  apply hy.not_gt
  have he : reduced w i s i < w i := by
    rw [reduced,grow,ite_eq_left rfl]
    exact div_lt_self (hm.pos i) (by nlinarith)
  apply sum_lt_sum _ ⟨i,mem_univ _,he⟩
  intro j _
  by_cases hj : j = i
  · subst j;exact he.le
  simp [reduced,grow,hj]

end RA18.Weight
