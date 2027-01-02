module

public import LogRank.CoronaCorrection
public import LogRank.BrookFirePair
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exponential control of a derivative costs only the inverse slope on an interval of arbitrary length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corona

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t r T : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}
    {w τ v : I → ℝ} {X Y : ℝ → I → R} {L : R →ₗ[ℝ] ℝ}

open Set

def race (c a t : ℝ) := exp (-c*(t-a))

theorem race_deriv (c a t : ℝ) : HasDerivAt (race c a) (-c * race c a t) t := by
  rw [mul_comm (-c)]
  unfold race
  simpa only [mul_one] using
    (((hasDerivAt_id' t).sub_const a).const_mul (-c)).exp

theorem race_pos (c a t : ℝ) : 0 < race c a t := exp_pos _

theorem race_le {c a t : ℝ} (hc : 0 ≤ c) (ha : a ≤ t) : race c a t ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sub_nonneg.mpr ha))

theorem comparison {c a b e : ℝ} {p : ℝ → ℝ}
    (hc : 0 < c) (he : 0 ≤ e) (ht : a ≤ t) (hb : t ≤ b)
    (hd : ∀ s ∈ Icc t b, ∃ v, HasDerivAt p v s ∧ v ≤ e * race c a s) :
    p b - p t ≤ e/c := by
  let q (s : ℝ) := p s + e/c * race c a s
  have hg (s) (hs : s ∈ Icc t b) : ∃ y, HasDerivAt q y s ∧ y ≤ 0 := by
    obtain ⟨y,hp,hv⟩ := hd s hs
    refine ⟨_,hp.add ((race_deriv c a s).const_mul (e/c)),?_⟩
    rw [← mul_assoc,mul_neg,div_mul_cancel₀ _ hc.ne']
    linarith only [hv]
  have hm : AntitoneOn q (Icc t b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t b)
    · exact fun s hs => (hg s hs).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun s hs =>
        (hg s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
    intro s hs
    obtain ⟨y,hy,hy'⟩ := hg s (interior_subset hs)
    exact hy.deriv.le.trans hy'
  have hu := hm (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  have hn : 0 ≤ e/c := by positivity
  have hh := (le_add_of_nonneg_right (mul_nonneg hn (race_pos c a b).le) :
    p b ≤ q b).trans hu
  exact sub_le_iff_le_add'.mpr (hh.trans (add_le_add le_rfl
    (mul_le_of_le_one_right hn (race_le hc.le ht))))

end LogRank.Corona
