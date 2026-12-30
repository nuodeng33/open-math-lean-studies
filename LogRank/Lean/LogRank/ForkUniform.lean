module

public import LogRank.ForkFirst
public import LogRank.ForkProject

/-! A single quotient controls collision entropy loss against every subsequent additive mask. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Real
open scoped Classical
open LogRank.Spread
variable {A B C D I J G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype G] [AddCommGroup G]
variable {u b t a e l m : ℝ} {n k : ℕ}

theorem second (ht : Binary G) (p q v : Law G) (n : ℕ)
    (hv : R v v = 0) (hs : ∀ w : Law G, R w w = 0 →
        firstBill n * (Fork.loss (plus p v) w - H v) ≤ H w - H v) :
    ((n:ℝ)+1) * shared p q v ≤ 3086 * H (plus p q) := by
  let z := (plus p q)
  let t := (n:ℝ)+1
  let a := t*2^n
  have ht₁ : 1 ≤ t := le_add_of_nonneg_left (by positivity)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le ht₁ (one_le_pow₀ (by norm_num))
  have he := entropy_nn z
  have hi : (2:ℝ)^n * H z ≤ a * (H z / t) := by
    apply le_of_eq
    unfold a
    field_simp
  obtain ⟨w,hw,hc,hr⟩ := prepare_all z v hv n ha hi
  have hnear := regular_shared ht p q w ha (div_nonneg he ht₀.le) hr
  have heq : firstBill n = a * 2^(n+1) * t := by
    change t*t*(2:ℝ)^(n+1)*2^n = t*2^n*2^(n+1)*t
    ring
  have he' : t*(Fork.loss (plus p v) w - H v) ≤ H z := by
    apply le_of_mul_le_mul_left _ (show 0 < a*(2:ℝ)^(n+1) from
      mul_pos (zero_lt_one.trans_le ha) (by positivity))
    rw [← mul_assoc,← heq,mul_assoc a]
    exact (hs w hw.1).trans hc
  have hq : t*shared p q w ≤ 3084*H z+H z := by
    apply (mul_le_mul_of_nonneg_left hnear ht₀.le).trans
    change t*(rate n*H z+H z/t) ≤ _
    rw [mul_add t,← mul_assoc t,mul_div_cancel₀ _ ht₀.ne']
    exact add_le_add_left (mul_le_mul_of_nonneg_right (rate_le n) he) _
  change t*shared p q v ≤ 3086*H z
  linarith only [he',hq,mul_le_mul_of_nonneg_left (transfer p q v w hv hw) ht₀.le]

theorem uniform (ht : Binary G) (p : Law G) (n : ℕ) :
    ∃ v : Law G, R v v = 0 ∧ H v ≤ 2*firstBill n*H p ∧
      ∀ q : Law G, ((n:ℝ)+1)*shared p q v ≤ 3086*(H p + H q) := by
  obtain ⟨v,hv,hc,hs⟩ := first p n
  exact ⟨v,hv,hc,fun q => (second ht p q v n hv hs).trans
    (mul_le_mul_of_nonneg_left (entropy_add p q) (by norm_num))⟩

/-- The projection is chosen before the entire second probability law. -/
theorem dispersion [Module (ZMod 2) G] (ht : Binary G) (p : Law G) (n : ℕ) :
    ∃ proj : G →ₗ[ZMod 2] G, (∀ x, proj (proj x) = proj x) ∧
      Real.log (Fintype.card (LinearMap.ker proj) : ℝ) ≤ 2*firstBill n*H p ∧
      ∀ q : Law G, ((n:ℝ)+1)*Fork.loss (law p proj) q ≤ 3086*(H p + H q) := by
  obtain ⟨v,hv,hc,hs⟩ := uniform ht p n
  obtain ⟨proj,hi,hk,hx⟩ := projected ht v hv
  exact ⟨proj,hi,hk.trans_le hc,fun q =>
    (mul_le_mul_of_nonneg_left (hx p q) (by positivity : (0:ℝ) ≤ n+1)).trans (hs q)⟩

end LogRank.Fork
