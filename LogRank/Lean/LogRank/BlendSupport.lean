module

public import LogRank.GradeResult

/-! The logarithmic rank parameter and the number of norm reductions can be chosen independently. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Blend

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression Grade LogRankConjecture
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a p : ℕ}
set_option exponentiation.threshold 70000


open Real

structure Support (b p : ℕ) : Prop where
  big : 32 ≤ b
  wide : 2^(64*(2*p+4)) ≤ b

theorem Support.two (h : Support b p) : 2*p+2 ≤ b :=
  (show 2*p+2 ≤ 64*(2*p+4) by omega).trans ((Nat.lt_two_pow_self.le).trans h.wide)

theorem Support.rank (h : Support b k) (hr : r ≤ b^k) : RankRoom (r^2+r) (b^16) := by
  have h₁ := h.big
  have h₂ : b ≤ b^16 := Nat.le_self_pow (by decide) _
  apply rankRoom_quadratic (by omega) (hr.trans (Nat.pow_le_pow_left h₂ _))
  exact h.wide.trans h₂

theorem Support.width (h : Support b k) (hr : r ≤ b^k) : cutWidth (r^2+r) (b^16) ≤ b^(2*k+1028) := by
  have h₁ := h.big
  have h₂ : 2 ≤ b := by omega
  have ha := Nat.mul_le_mul h₂ (quadratic_width h₂ hr)
  unfold cutWidth
  apply (Nat.mul_le_mul_right _ ha).trans
  rw [← pow_succ',← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem Support.charge (h : Support b k) (hr : r ≤ b^k) :
    1 + (↑(b^16):ℝ)^64 * log ((↑(r^2+r):ℝ)+1) ≤ (b:ℝ)^1027 := by
  have ht := h.two
  have h₂ : 2 ≤ b := by omega
  have hlog := log_polynomial h₂ ht (by omega) (quadratic_width h₂ hr)
  rw [Nat.cast_add,Nat.cast_one] at hlog
  have hp : 2 ≤ (b:ℝ) := by exact_mod_cast h₂
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog
    (by positivity : (0:ℝ) ≤ (↑(b^16):ℝ)^64)))
  rw [Nat.cast_pow,← pow_mul,← pow_add,show 16*64+2 = 1026 by decide,
    pow_succ (b:ℝ) 1026]
  have he := one_le_pow₀ (n := 1026) (b_one h₂)
  linarith only [he,mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ (b:ℝ)^1026)]

end LogRank.Blend
