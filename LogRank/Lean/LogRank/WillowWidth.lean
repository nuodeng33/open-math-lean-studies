module

public import LogRank.RillRunBudget
public import LogRank.RillRunEnergy

/-! Pay for the test span independently of the physical degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Willow

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine RillRun
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L W : ℕ}
    {f : X → Y → Bool} {c A : ℝ}

/-- The width allowance is independent of the inverse cut-off. -/
structure Span (n B L W : ℕ) : Prop where
  cap : 2*W+1034 ≤ B
  valid : Frost.Scale (16*n) (exponent n W) L

namespace Span

variable (hs : Span n B L W) (h : Plan n p s B k L c)

include hs in
theorem higher (ha : 1 ≤ a) :
    Frost.Scale (16*n) (exponent n W) (L^a) := by
  obtain ⟨b,he,hb⟩ := hs.valid
  refine ⟨b^a,?_,Frost.raise_base hb (Nat.le_self_pow (by omega) _)⟩
  rw [he,← pow_mul,← pow_mul,Nat.mul_comm]

include hs h in
theorem budget (ha₀ : 1 ≤ a) (ha : a ≤ n^2) (hr : r ≤ B^W) :
    Frost.Budget r (B^a) W (16*n) (exponent n W) (L^a) (B^tally n) := by
  have hb := h.toParameters.lo
  have hB : 0 < B := by omega
  have hu := quadratic_width hb hr
  have hh : B ≤ B^a := Nat.le_self_pow (by omega) _
  refine ⟨hb.trans hh,hs.higher ha₀,?_,?_,h.precision a,?_⟩
  · have hp : B ≤ (L^a)^n := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,h.perfect]; exact hh
    rw [exponent,pow_mul]
    exact (Nat.le_succ _).trans (hu.trans (Nat.pow_le_pow_left hp _))
  · exact (h.width a _).trans (Ribbon.width (hb.trans hh)
      (hr.trans (Nat.pow_le_pow_left hh _)))
  have hlog := log_polynomial hb (show 2*W+2 ≤ B by have := hs.cap;omega) (by omega) hu
  rw [Nat.cast_add,Nat.cast_one] at hlog
  have he : 0 ≤ Real.log ((↑(r^2+r):ℝ)+1) := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h₂ : (2:ℝ) ≤ B := by exact_mod_cast hb
  have h₁ : 1 ≤ (B:ℝ)^(64*n^2+8*n+2) := one_le_pow₀ (b_one hb)
  apply le_trans (add_le_add le_rfl (mul_le_mul (h.retain ha) hlog he (by positivity)))
  rw [← pow_add,Nat.cast_pow,← pow_mul]
  apply le_trans _ (pow_le_pow_right₀ (b_one hb) (tally_bounds n).1)
  rw [pow_succ' (B:ℝ) (64*n^2+8*n+2)]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (B:ℝ)^(64*n^2+8*n+2))]

include hs h in
theorem charged [Fintype Z] {w : Z → ℕ} {z : X → Z → ℝ} (ha : a ≤ n^2)
    (hz : Width (B^a) (RillRun.charge n B t+stepCost W*(2*k)) w z) :
    Width B (RillRun.charge n B (t+1)) w z := by
  have hB := h.toParameters.lo
  have hn := h.large
  have hc : stepCost W ≤ B := by unfold stepCost;have := hs.cap;omega
  have hk : 2*k ≤ B := by have := h.cap;omega
  have he : stepCost W*(2*k) ≤ RillRun.charge n B t := by
    apply (Nat.mul_le_mul hc hk).trans
    rw [← sq]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2*n^2)^t))
  apply Slope.back hB _ hz
  apply (Nat.mul_le_mul ha (Nat.add_le_add le_rfl he)).trans_eq
  rw [RillRun.charge,RillRun.charge,pow_succ _ t]
  ring

include hs in
theorem small_rank (hr : r+1 ≤ B^W) : r+1 ≤ 2^(B^3) := by
  have hw : W ≤ B := by have := hs.cap;omega
  apply hr.trans
  apply (Nat.pow_le_pow_left (show B ≤ 2^B from Nat.lt_two_pow_self.le) _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (hw.trans (Nat.le_self_pow (by decide : 2 ≠ 0) B))

end Span

end LogRank.Willow
