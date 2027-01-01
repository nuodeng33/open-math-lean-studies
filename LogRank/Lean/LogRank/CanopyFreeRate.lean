module

public import LogRank.CanopyFreeSplit

/-! The same total coefficient and power price work after removing the ambient bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyFree

open Finset Real Matrix Jet Moment Module Compression Canopy
open scoped Classical
variable {K d e g p m n : ℕ} {R a b δ : ℝ}

variable {H J Z X : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {x : X → H → ℝ}

theorem rating {a b t A B M F u v : ℝ}
    (hb : 0 < b) (hR : 0 < R)
    (hs : a*b^n ≤ R*b) (hm : 0 ≤ M) (hF : 0 ≤ F)
    (hA : A ≤ M*a/R) (hB : B ≤ M*b)
    (hu : u^n ≤ A * F) (hv : v^n ≤ B * F)
    (ht : 0 ≤ t) (ht' : t ≤ (12/5)*u + (18/5)*(v/b)) :
    t^n ≤ M * (rate b n * F) := by
  have h₁ : u^n ≤ M*b/b^n * F := by
    apply hu.trans
    apply mul_le_mul_of_nonneg_right _ hF
    apply hA.trans
    rw [div_le_div_iff₀ hR (by positivity),mul_assoc,mul_assoc,mul_comm b R]
    exact mul_le_mul_of_nonneg_left hs hm
  have h₂ : (v/b)^n ≤ M*b/b^n * F := by
    rw [div_pow,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hv.trans (mul_le_mul_of_nonneg_right hB hF)) (by positivity)
  have he : t ≤ 6 * max u (v/b) := by
    linarith only [ht',le_max_left u (v/b),le_max_right u (v/b)]
  refine (pow_le_pow_left₀ ht he n).trans ?_
  rw [mul_pow]
  have h₃ : max u (v/b) ^ n ≤ M*b/b^n * F := by
    rcases le_total u (v/b) with hu' | hu'
    · rw [max_eq_right hu']; exact h₂
    rw [max_eq_left hu']; exact h₁
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 6^n)).trans_eq
    (by unfold rate;ring)

theorem branch_step {Q : Matrix Z (Deck H J (m+1)) ℝ}
    {A B : Matrix (Deck H J m) (Deck H J m) ℝ} {S : Finset X}
    (hk : 0 < K) (hr : 0 < R)
    (ht : (K:ℝ)^4000 * ((K:ℝ)^2400)^n ≤ R * (K:ℝ)^2400)
    (ha : Angle.mass A ≤ Angle.mass Q * (K:ℝ)^4000 / R)
    (hb : Angle.mass B ≤ Angle.mass Q * (K:ℝ)^2400)
    (hA : Safe K n x V A) (hB : Safe K n x S B) :
    Safe K n x ((V ∩ S) ∩ (U.filter fun j => ¬ Fault K x Q A B j)) Q := by
  intro i hi v hv
  obtain ⟨_,hj⟩ := mem_inter.mp (hi m (by omega))
  have hx : Paid K (test Q (branch x i v (m+1))) (test A (branch x i v m)) (test B (branch x i v m)) :=
    of_not_not fun hg => (mem_filter.mp hj).2 ⟨branch x i v m,hg⟩
  rw [pow_succ']
  exact rating (by positivity) hr ht (Angle.mass_nn _)
    (pow_nonneg (rate_nonneg (by positivity) n) m) ha hb
    (hA i (hi.prev (inter_subset_left.trans inter_subset_left)) v hv)
    (hB i (hi.prev (inter_subset_left.trans inter_subset_right)) v hv)
    (test_nonneg _ _) hx.total

end LogRank.CanopyFree
