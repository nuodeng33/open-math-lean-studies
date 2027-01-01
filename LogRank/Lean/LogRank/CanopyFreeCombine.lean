module

public import LogRank.CanopyFreeRestore
public import LogRank.CanopyFreeSpectrum

/-! A weighted sum preserves the original total coefficient six and supplies an extra estimate at zero top cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyFree

open Finset Real Matrix Jet Moment Module Compression Canopy
open scoped Classical
variable {K d e g p m n : ℕ} {R a b δ : ℝ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {U : Finset Y} {x : Y → H → ℝ} {Q : Matrix Z (H × L) ℝ}
    {A B P D : Matrix L L ℝ}

theorem add_bound (Q : Matrix Z (H × L) ℝ) (u : H → ℝ) (v w : L → ℝ)
    (ha : 0 < a) (hab : a*b = 1) :
    test Q (tens u (v+w)) ≤ (1+a)*test Q (tens u v) + (1+b)*test Q (tens u w) := by
  have he : tens u (v+w) = tens u v + tens u w := by
    funext i
    simp only [tens,Pi.add_apply,mul_add]
  rw [he,test,mulVec_add]
  exact weighted_add _ _ ha hab

structure Paid (K : ℕ) (s u v : ℝ) : Prop where
  total : s ≤ (12/5)*u + (18/5)*(v/(K:ℝ)^2400)
  high : s ≤ 2*u + 5/(K:ℝ)^2400*v
  low : u = 0 → s ≤ 3/(K:ℝ)^2400*v

theorem combine {u : H → ℝ} (hk : 0 < K) (hq : Contractive Q) (hu : u ⬝ᵥ u ≤ 1)
    (hc : CanopySplit.Decomp (rightShape Q)ᵀ a ((K:ℝ)^2400) A B P D)
    (v : L → ℝ)
    (hm : test Q (tens u (P *ᵥ v)) ≤ 11/10 * (1/(K:ℝ)^2400 * en (P *ᵥ v))) :
    Paid K (test Q (tens u v)) (test A v) (test B v) := by
  have h₁ : test Q (tens u (A *ᵥ v)) ≤ test A v := by
    apply (hq _).trans
    rw [tens_sq]
    exact mul_le_of_le_one_left (Angle.nn _) hu
  have h₂ : test Q (tens u (D *ᵥ v)) ≤ test (rightShape Q)ᵀ (D *ᵥ v) := by
    rw [section_test,← CanopySplit.section_mass]
    exact Moment.test_mass _ hu
  have hp : test Q (tens u (P *ᵥ v + D *ᵥ v)) ≤ 21/10 * (test B v/(K:ℝ)^2400) := by
    apply (add_bound Q u (P *ᵥ v) (D *ᵥ v)
      (by norm_num : (0:ℝ)<10/11) (by norm_num : (10/11:ℝ) * (11/10) = 1)).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hc.lower v) (by positivity)) (by norm_num : (0:ℝ) ≤ 21/10))
    change (1+10/11:ℝ) * (11/10*(1/(K:ℝ)^2400 * test P v)) + _ ≤ _
    rw [add_div,mul_div_cancel_left₀ _ (by positivity)]
    exact le_of_eq (by ring)
  have he : A *ᵥ v + (P *ᵥ v + D *ᵥ v) = v := by
    rw [← add_mulVec,← add_mulVec,hc.sum,one_mulVec]
  have hn : 0 ≤ test B v/(K:ℝ)^2400 := div_nonneg (test_nonneg _ _) (by positivity)
  constructor
  · have ht := add_bound Q u (A *ᵥ v) (P *ᵥ v + D *ᵥ v)
      (by norm_num : (0:ℝ)<7/5) (by norm_num : (7/5:ℝ)*(5/7) = 1)
    rw [he] at ht
    linarith only [h₁,hp,ht]
  · have ht := CanopySplit.test_add Q u (A *ᵥ v) (P *ᵥ v + D *ᵥ v)
    rw [he] at ht
    rw [div_mul_eq_mul_div,mul_div_assoc]
    linarith only [h₁,hp,ht,hn]
  intro ha
  rw [test,dotProduct_self_eq_zero] at ha
  rw [ha,zero_add] at he
  rw [he] at hp
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [hp,hn]

end LogRank.CanopyFree
