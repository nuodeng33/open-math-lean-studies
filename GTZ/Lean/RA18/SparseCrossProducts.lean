module

public import RA18.SparseCrossBudget
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only the coordinates added by a competing selection contribute to the mixed product. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
def mixed (A : Matrix ι (Fin r) ℝ) (x y : Fin r → ℝ) (i : ι) :=
  (A *ᵥ x) i * (A *ᵥ y) i

namespace Data
variable (Q : Data A w)

omit [DecidableEq ι] in
private theorem pay_exact {i : ι} {S : Tests A w} (hi : i ∈ S.val) :
    Real.sqrt (w i) * Q.pay i S = Q.val i S := by
  have hp := Q.hm.pos i
  have hq := Real.sqrt_pos.mpr hp
  have he : Joint.select S.val w i = 1 - w i := by simp [Joint.select,hi]
  rw [pay,b,dev,he,mul_add,mul_div_cancel₀ _ hq.ne',← mul_assoc,Real.mul_self_sqrt hp.le]
  ring

theorem mixed_eq (I : Finset ι) (x : Fin r → ℝ) (S : Tests A w) (i : I) :
    Q.coeff (left A w I *ᵥ x) S i =
      if i.val ∈ S.val then mixed A x (Q.z S) i.val else 0 := by
  rw [coeff,left_eval]
  by_cases hi : i.val ∈ S.val
  · rw [ite_eq_left hi,mul_comm _ ((A *ᵥ x) i.val),mul_assoc,Q.pay_exact hi]
    rfl
  rw [ite_eq_right hi,Q.pay_zero hi,mul_zero]

theorem mixed_sum (I : Finset ι) (x : Fin r → ℝ) (S : Tests A w) :
    (left A w I *ᵥ x) ⬝ᵥ (fun i => Q.pay i.val S) =
      ∑ i ∈ S.val \ Iᶜ, mixed A x (Q.z S) i := by
  change ∑ i : I, Q.coeff (left A w I *ᵥ x) S i = _
  simp_rw [Q.mixed_eq]
  rw [show (∑ i : I, if i.val ∈ S.val then mixed A x (Q.z S) i.val else 0) =
    ∑ i ∈ I, if i ∈ S.val then mixed A x (Q.z S) i else 0 from
      sum_attach I (fun i => if i ∈ S.val then mixed A x (Q.z S) i else 0)]
  rw [← sum_filter,filter_mem_eq_inter,sdiff_eq_inter_compl,compl_compl,inter_comm]

theorem mixed_sq (I : Finset ι) (x : Fin r → ℝ) (S : Tests A w) :
    sq (Q.coeff (left A w I *ᵥ x) S) =
      ∑ i ∈ S.val \ Iᶜ, (mixed A x (Q.z S) i)^2 := by
  simp only [sq,Q.mixed_eq,ite_pow,zero_pow (by decide : 2 ≠ 0)]
  rw [show (∑ i : I, if i.val ∈ S.val then (mixed A x (Q.z S) i.val)^2 else 0) =
    ∑ i ∈ I, if i ∈ S.val then (mixed A x (Q.z S) i)^2 else 0 from
      sum_attach I (fun i => if i ∈ S.val then (mixed A x (Q.z S) i)^2 else 0)]
  rw [← sum_filter,filter_mem_eq_inter,sdiff_eq_inter_compl,compl_compl,inter_comm]

include Q in
theorem left_pos {x : Fin r → ℝ} (hx : x ≠ 0) (hn : gap A w Iᶜ x ≤ 0) :
    0 < sq (left A w I *ᵥ x) := by
  rw [Q.slack] at hn
  by_contra! h
  have h₁ := (sq_zero_iff _).mp (le_antisymm h (sq_nonnegative _))
  have h₂ := (sq_zero_iff _).mp (le_antisymm ((sub_nonpos.mp hn).trans h) (sq_nonnegative _))
  exact hx (Q.inject I x h₁ h₂)

theorem outward (T : Finset ι) (x : Fin r → ℝ) (hn : gap A w T x ≤ 0) :
    (∑ S, Q.p S * (∑ i ∈ S.val \ T, mixed A x (Q.z S) i)^2) ≤
      sq (left A w Tᶜ *ᵥ x) * ∑ i, w i := by
  have hh := Q.estimate (I := Tᶜ) x (by rwa [compl_compl])
  simpa only [Q.mixed_sum,compl_compl] using hh

theorem outward_energy (T : Finset ι) (x : Fin r → ℝ) :
    (∑ S, Q.p S * ∑ i ∈ S.val \ T, (mixed A x (Q.z S) i)^2) =
      sq (left A w Tᶜ *ᵥ x) := by
  simpa only [Q.mixed_sq,compl_compl] using Q.products_unit (left A w Tᶜ *ᵥ x)

end Data

end RA18.Weight.Universal
