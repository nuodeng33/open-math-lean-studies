module

public import LogRank.StatePickGap
public import LogRank.StatePickPrice

/-! One child of a binary mixture is charged only its own mass. The other child can be empty. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {M N L : Matrix X X ℝ}
namespace View
variable (V : View M) (W : View N)

theorem mixture (U : View L) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a • M + b • N = c • L) (h' : a+b=c) :
    a*mass (V.rt-U.rt) ≤ a*V.val+b*W.val-c*U.val := by
  have hh (e : ℝ) :
      a*(M*U.price e).trace+b*(N*U.price e).trace = c*(U.val+L.trace) := by
    have h₁ := congrArg (fun A : Matrix X X ℝ => (A * U.price e).trace) h
    simpa only [Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,
      U.tangent] using h₁
  have hall (e : ℝ) (he : 0 < e) :
      a*mass (V.rt-U.rt) ≤ a*V.val+b*W.val-c*U.val+c*Fintype.card X*e := by
    have hh' := hh e
    rw [← h'] at hh' ⊢
    linarith only [hh', mul_le_mul_of_nonneg_left (V.gap U he) ha,
      mul_le_mul_of_nonneg_left (W.gap U he) hb,mul_nonneg hb (mass_nn (W.rt-U.rt))]
  by_contra! hx
  let gap := a*mass (V.rt-U.rt) - (a*V.val+b*W.val-c*U.val)
  have hp : 0 < gap := sub_pos.mpr hx
  have h₀ : 0 ≤ c := h' ▸ add_nonneg ha hb
  let w := c*Fintype.card X
  have hw : 0 ≤ w := by unfold w; positivity
  have ht := hall (gap/(w+1)) (by positivity)
  have hz : w*(gap/(w+1)) < gap := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [hp]
  unfold w gap at hz ht
  linarith only [ht,hz]

end View

end LogRank.StatePick
