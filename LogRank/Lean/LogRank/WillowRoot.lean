module

public import LogRank.WillowWidth

/-! Allow extra width digits at the same physical order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Willow

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine RillRun
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L W : ℕ}
    {f : X → Y → Bool} {c A : ℝ}

def target (n W : ℕ) :=
  exponent n W*(8*(16*n))+2*(16*n)*(8*(16*n))

def factor (n : ℕ) :=
  MatchScale.height (16*n) (target n 1) + ((2*(16*n)+28)*(16*n)+16) + 1036

private theorem depth (hw : 1 ≤ W) :
    MatchScale.height (16*n) (target n W) ≤ factor n*W := by
  have hf : MatchScale.height (16*n) (target n 1) ≤ factor n := by
    unfold factor
    omega
  apply le_trans _ (Nat.mul_le_mul_right W hf)
  unfold MatchScale.height
  rw [Nat.mul_assoc (MatchScale.length _)]
  apply Nat.mul_le_mul_left
  unfold target exponent
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hw
  rw [hv]
  ring_nf
  omega

theorem factor_ge (n : ℕ) : 1036 ≤ factor n := by unfold factor;omega

theorem span_of_root (h : Plan n (period n*q) s B k L c) (hw : 1 ≤ W)
    (hd : 2^(factor n*W) ≤ s^q) : Span n B L W ∧ 2^(2*W) ≤ B := by
  have hn := h.large
  have hp : 0 < period n := by unfold period;positivity
  have hs : 0 < s := by have := h.toParameters.two;omega
  have hu := Nat.lt_two_pow_self.le.trans hd
  have hb : s^q ≤ B := by
    rw [h.power]
    exact Nat.pow_le_pow_right hs (Nat.le_mul_of_pos_left _ hp)
  have hm := Nat.mul_le_mul_right W (factor_ge n)
  have h₀ := Nat.le_mul_of_pos_right (factor n) hw
  refine ⟨⟨by omega, s^q,?_,by omega,?_,?_⟩,?_⟩
  · have he : L^n = ((s^q)^(8*(16*n)))^n := by
      rw [h.perfect,h.power,← pow_mul,← pow_mul]
      unfold period
      congr 1
      ring
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (Nat.zero_le _) he.le)
      (le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (Nat.zero_le _) he.ge)
  · apply le_trans _ (h₀.trans hu)
    unfold factor
    omega
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (depth hw)).trans hd
  exact (Nat.pow_le_pow_right (by decide) (by omega : 2*W ≤ factor n*W)).trans (hd.trans hb)

/-- Raising the detector radix to fit the rank costs only a linear
addition in the number of width digits. -/
theorem boost (n : ℕ) (hq : 1 ≤ q) (hs : 2^(factor n) ≤ s) (W : ℕ) :
    ∃ s' : ℕ, s ≤ s' ∧ 2^(factor n*W) ≤ s'^q ∧
      s'^(period n*q) ≤ s^(period n*q)*2^(period n*factor n*W) := by
  let j := W/q
  let m := 2^(factor n*j)
  have h₁ : q*j ≤ W := Nat.mul_div_le W q
  have h₂ : W ≤ q*(1+j) := by
    have he := Nat.mod_add_div W q
    have hl := Nat.mod_lt W hq
    unfold j
    rw [Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨s*m,Nat.le_mul_of_pos_right _ (by unfold m;positivity),?_,?_⟩
  · apply (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (factor n) h₂)).trans
    rw [Nat.mul_comm q,← Nat.mul_assoc,pow_mul]
    apply Nat.pow_le_pow_left
    rw [Nat.mul_add,Nat.mul_one,pow_add]
    exact Nat.mul_le_mul_right _ hs
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  unfold m
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (le_of_eq (by ring))
    (Nat.mul_le_mul_left (period n*factor n) h₁)

end LogRank.Willow
