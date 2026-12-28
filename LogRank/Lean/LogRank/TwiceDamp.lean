module

public import LogRank.TwiceBase

/-! Only words of length at least two contribute to the interior of the split. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X : Type} {m D : ℕ} {δ θ L R ε : ℝ}
variable [Fintype Z] {p v : Key Z d → ℝ}

omit [Fintype Z] in
theorem shrink_degree (δ : ℝ) (hp : DegreeLE p k) : DegreeLE (dilate δ p) k := by
  intro a ha
  rw [dilate,hp _ ha,mul_zero]

omit [Fintype Z] in
theorem shrink_empty (δ : ℝ) (hz : p (empty Z d) = 0) :
    dilate δ p (empty Z d) = 0 := by rw [dilate,hz,mul_zero]

theorem shrink_energy (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hn : en p ≤ 1)
    (hz : ∀ a : Key Z d, a.val.length < k → p a = 0) :
    en (dilate δ p) ≤ (δ^k)^2 := by
  apply le_trans _ (mul_le_of_le_one_right (sq_nonneg (δ^k)) hn)
  rw [en_sum,en_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [dilate,mul_pow]
  rcases lt_or_ge a.val.length k with ha|ha
  · rw [hz a ha,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one hδ hδ' ha) 2) (sq_nonneg _)

theorem shrink_one (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hn : en p ≤ 1)
    (hz : p (empty Z d) = 0) : en (dilate δ p) ≤ δ^2 := by
  apply (shrink_energy (k := 1) hδ hδ' hn ?_).trans (by rw [pow_one])
  intro a ha
  have hh : a = empty Z d := Subtype.ext (List.length_eq_zero_iff.mp (by omega))
  rwa [hh]

theorem cut_identity (δ : ℝ) (p : Key Z d → ℝ) :
    damp Z d 2 *ᵥ dilate (2*δ) p = dilate δ p := by
  funext a
  rw [damp_apply,dilate,mul_pow,mul_assoc,inv_mul_cancel_left₀ (by positivity)]
  rfl

theorem cut_small (hδ : 0 ≤ δ) (hδ' : 2*δ ≤ 1) (hn : en p ≤ 1) :
    en (cut Z d *ᵥ dilate δ p) ≤ 1 := by
  rw [← cut_identity δ, mulVec_mulVec]
  refine (cut_damp_contractive Z d _).trans ?_
  have h := shrink_energy (k := 0) (by positivity) hδ' hn (by simp)
  simpa only [pow_zero,one_pow,en] using h

theorem above_energy (p : Key Z d → ℝ) (j : ℕ) : en (above j p) ≤ en p := by
  rw [en_sum,en_sum]
  refine sum_le_sum fun a _ => ?_
  rw [above]
  split <;> simp [sq_nonneg]

theorem cut_short (hδ : 0 ≤ δ) (hδ' : 2*δ ≤ 1) (hn : en p ≤ 1) :
    en (cut Z d *ᵥ dilate δ (above 1 p)) ≤ (4*δ^2)^2 := by
  rw [← cut_identity δ, mulVec_mulVec]
  refine (cut_damp_contractive Z d _).trans ?_
  rw [show 4*δ^2 = (2*δ)^2 by ring]
  apply shrink_energy (by positivity) hδ' ((above_energy p _).trans hn)
  intro a ha
  exact ite_eq_right (by omega)

theorem interior_energy (hδ : 0 ≤ δ) (hδ' : 2*δ ≤ 1) (hn : en p ≤ 1) :
    Angle.mass (PairTest.interior (k := d) (dilate δ p)) ≤ (4*δ^2)^2 := by
  apply le_trans _ (cut_short hδ hδ' hn)
  rw [Angle.mass_sum,en_sum,Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [PairTest.interior,Matrix.of_apply]
  split
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg _
  next h =>
    have ha : a.val.length ≠ 0 :=
      fun he => h (Or.inl (Subtype.ext (List.length_eq_zero_iff.mp he)))
    have hb : b.val.length ≠ 0 :=
      fun he => h (Or.inr (Subtype.ext (List.length_eq_zero_iff.mp he)))
    apply le_of_eq
    congr 1
    apply sum_congr rfl
    intro w _
    by_cases hw : 1 < w.val.length
    · rw [dilate,dilate,above,ite_eq_left hw]
    dsimp only
    rw [cut_length a b w (by omega),zero_mul,zero_mul]

end LogRank.PairTest
