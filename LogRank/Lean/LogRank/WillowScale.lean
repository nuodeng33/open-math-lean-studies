module

public import LogRank.WillowRoot
public import LogRank.WillowDiscrete
public import LogRank.RillRunBefore

/-! Separate the two parameters before rounding the decreasing schedule. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Willow

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine RillRun
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L W : ℕ}
    {f : X → Y → Bool} {c A : ℝ}

def extra (n : ℕ) := period n * factor n * output n

private theorem price (hn : 8 ≤ n) (hp : n*period n ≤ p)
    (h : Parameters p s B) (hs : s ≤ u)
    (hA : A^2 ≤ (B:ℝ)^(input n*p)) :
    |A| ≤ ((↑(u^(period n*(p/period n))):ℝ))^(RillRun.first n (period n*(p/period n))) := by
  have h₀ : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s by have := h.two;omega)
  have h₁ : 1 ≤ (u:ℝ) := h₀.trans (Nat.cast_le.mpr hs)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [sq_abs,Nat.cast_pow,← pow_mul]
  apply hA.trans
  rw [h.power,Nat.cast_pow,← pow_mul,← pow_mul]
  apply (pow_le_pow_right₀ h₀ (rounding hn hp)).trans
  apply (pow_le_pow_left₀ (Nat.cast_nonneg s) (Nat.cast_le.mpr hs) _).trans
  apply pow_le_pow_right₀ h₁
  exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (initial_exponent _ _))

/-- A fixed rank allowance multiplies the integer protocol cost by an
exponential in the square root of the logarithm of rank. -/
theorem scaled (hn : 8 ≤ n) (hi : Grade.RillCap.Inverse n) :
    ∃ m : ℕ, ∀ p s B : ℕ, m ≤ p → Parameters p s B →
      ∀ W r, 1 ≤ W → r+1 ≤ 2^(2*W*W) →
        ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
          (commMatrix f).rank ≤ r → ∀ A : ℝ, Affordable f A → A^2 ≤ (B:ℝ)^(input n*p) →
            detCommComplexity f ≤ B^(output n)*2^(extra n*W) := by
  obtain ⟨m,hm⟩ := feasible hn
  refine ⟨max (2^(factor n)) (max (n*period n) (period n*m)),?_⟩
  intro p s B hp h W r hw hr X Y _ _ f hf A hfA hA
  simp only [max_le_iff] at hp
  obtain ⟨hs,hp₀,hp₁⟩ := hp
  have h₀ : 0 < period n := by unfold period;positivity
  let q := p/period n
  have hq : period n*q ≤ p := Nat.mul_div_le p (period n)
  have hm₀ : m ≤ q := (Nat.le_div_iff_mul_le h₀).mpr (by rw [Nat.mul_comm];exact hp₁)
  have hq₀ : 1 ≤ q := (Nat.le_div_iff_mul_le h₀).mpr (by
    rw [Nat.one_mul]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < n)).trans hp₀)
  have hps : p ≤ s := (Nat.le_mul_of_pos_left _ (by decide)).trans h.scale
  obtain ⟨u,hu,hsize,hprice⟩ := boost n hq₀ (hs.trans hps) W
  have hparams : Parameters (period n*q) u (u^(period n*q)) :=
    ⟨by exact Nat.succ_le_of_lt (by positivity),h.big.trans hu,
      ((Nat.mul_le_mul_left _ hq).trans h.scale).trans hu,rfl⟩
  obtain ⟨k,L,c,hplan⟩ := hm q u _ hm₀ hparams
  obtain ⟨hwid,hfit⟩ := span_of_root hplan hw hsize
  have hr' : r+1 ≤ (u^(period n*q))^W := by
    rw [pow_mul] at hr
    exact hr.trans (Nat.pow_le_pow_left hfit _)
  apply (discrete hplan hwid hi hf hr' hfA (price hn hp₀ h hu hA)).trans
  have hb : s^(period n*q) ≤ B := by
    rw [h.power]
    exact Nat.pow_le_pow_right (by have := h.two;omega) hq
  apply (Nat.pow_le_pow_left hprice _).trans
  rw [mul_pow,← pow_mul (2:ℕ),extra,Nat.mul_right_comm _ W (output n)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)

end LogRank.Willow
