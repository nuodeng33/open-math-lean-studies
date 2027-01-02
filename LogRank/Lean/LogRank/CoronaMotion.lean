module

public import LogRank.CoronaCompare

/-! Dual estimates for a curve with exponentially decaying velocity. There is no dimension or interval-length loss. -/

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
variable {F G : FieldOf I} {c a b e : ℝ}

def scalar (d : ℕ) (G : FieldOf I) : FieldOf I →ₗ[ℝ] ℝ where
  toFun F := bracket d F G
  map_add' := fun _ _ => bracket_add_left ..
  map_smul' := fun c F => bracket_smul_left d c F G

def rms (d : ℕ) (F : FieldOf I) := √(sqMean d F)

theorem rms_nn (d : ℕ) (F : FieldOf I) : 0 ≤ rms d F := sqrt_nonneg _

theorem rms_sq (d : ℕ) (F : FieldOf I) : (rms d F)^2 = sqMean d F := sq_sqrt (sqMean_nn _)

theorem scalar_self (d : ℕ) (F : FieldOf I) : scalar d F F = (rms d F)^2 := by
  rw [rms_sq]
  exact bracket_self ..

theorem scalar_le (d : ℕ) (F G : FieldOf I) :
    scalar d G F ≤ rms d F * rms d G := by
  change bracket d F G ≤ _
  apply le_trans (le_abs_self _)
  simpa only [Fintype.sum_unique,vsq,rms] using
    (sum_bracket_bound d (fun _ : Unit => F) (fun _ => G))

theorem rms_dual (he : 0 ≤ e) (h : ∀ G, scalar d G F ≤ e * rms d G) :
    rms d F ≤ e := by
  rcases (rms_nn d F).eq_or_lt with hz|hp
  · exact hz.ge.trans he
  apply le_of_mul_le_mul_right _ hp
  rw [← sq,← scalar_self]
  exact h F

theorem travel (hc : 0 < c) (he : 0 ≤ e) (ht : a ≤ t) (hb : t ≤ b)
    {p q : ℝ → FieldOf I}
    (hd : ∀ s ∈ Icc t b, Tangent p (q s) s)
    (hs : ∀ s ∈ Icc t b, rms d (q s) ≤ e * race c a s) :
    rms d (p b-p t) ≤ e/c := by
  refine rms_dual (by positivity) fun G => ?_
  let H := scalar d G
  rw [map_sub,div_mul_eq_mul_div]
  refine comparison (p := fun s => H (p s)) hc (mul_nonneg he (rms_nn d G)) ht hb ?_
  intro s hu
  refine ⟨_,hd s hu H,(scalar_le _ _ _).trans ?_⟩
  rw [mul_right_comm e]
  exact mul_le_mul_of_nonneg_right (hs s hu) (rms_nn d G)

end LogRank.Corona
