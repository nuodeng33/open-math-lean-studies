module

public import LogRank.SlopeBase

/-! Use one alphabet price and one retention ledger for all choices of precision. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slope

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

variable [Fintype Z] {w : Z → ℕ} {z : X → Z → ℝ} {T U : X → Finset Y}

def charge (B t : ℕ) := B^3*1000^t

theorem change_base (hb : 2 ≤ B) (ha : 1 ≤ a) (hz : Width B C w z) :
    Width (B^a) C w z := by
  refine le_trans (sum_le_sum (s := univ) fun i _ => ?_) hz
  rw [letterMass,letterMass,Nat.cast_pow]
  split
  · rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by have := b_pos hb; positivity)
      (pow_le_pow_left₀ (by positivity) (le_self_pow₀ (b_one hb) (by omega)) _)
  exact le_rfl

theorem back (hb : 2 ≤ B) (ha : a*C ≤ K) (hz : Width (B^a) C w z) :
    Width B K w z := by
  refine le_trans (sum_le_sum (s := univ) fun i _ => ?_) hz
  rw [letterMass,letterMass,Nat.cast_pow,← pow_mul,← Nat.mul_assoc]
  split
  · rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by have := b_pos hb;positivity)
      (pow_le_pow_right₀ (b_one hb) (Nat.mul_le_mul_right _ ha))
  exact le_rfl

theorem charged (h : Settings p s B k c) (ha : a ≤ 470)
    (hz : Width (B^a) (charge B t+stepCost (34627200*p)*(2*k)) w z) :
    Width B (charge B (t+1)) w z := by
  have hB := h.toParameters.lo
  have hc : stepCost (34627200*p) ≤ B := by unfold stepCost;have := h.cap;omega
  have hk : 2*k ≤ B := le_trans (Nat.le_mul_of_pos_right _ (by have := h.many;omega)) h.count
  have he : stepCost (34627200*p)*(2*k) ≤ charge B t := by
    apply (Nat.mul_le_mul hc hk).trans
    rw [← sq]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < 1000^t))
  apply back hB _ hz
  apply (Nat.mul_le_mul_right _ ha).trans
  rw [charge,charge,pow_succ _ t,← mul_assoc (B^3)]
  unfold charge at he
  omega

theorem keep (h : Settings p s B k c) (ha : a ≤ 470) (ht : Ribbon.Counts (B^a) j T U) :
    Ribbon.Counts (B^470) j T U := by
  intro x
  obtain ⟨hs,hn,hq⟩ := ht x
  exact ⟨hs,hn,hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by have := h.toParameters.lo;omega) ha)) _)
    (by positivity))⟩

end LogRank.Slope
