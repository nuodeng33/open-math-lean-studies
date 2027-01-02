import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Outer

variable {I A : Type*}

/-- Reflect the sign of each block separately. -/
def turn (h : I → A → ℤ) (flip : I → A → A) (i : I) (x : A) : A :=
  if h i x < 0 then flip i x else x

theorem face (h : I → A → ℤ) (flip : I → A → A)
    (opp : ∀ i x, h i (flip i x) = - h i x) (i : I) (x : A) :
    h i (turn h flip i x) = ((h i x).natAbs : ℤ) := by
  unfold turn
  split
  · rw [opp]
    omega
  · omega

theorem value (h : I → A → ℤ) (flip : I → A → A)
    (F : I → A → ℂ) (same : ∀ i x, ‖F i (flip i x)‖ = ‖F i x‖) (i : I) (x : A) :
    ‖F i (turn h flip i x)‖ = ‖F i x‖ := by
  unfold turn
  split
  · exact same i x
  · rfl

theorem align [Fintype I] (R M : ℝ) (h : I → A → ℤ) (flip : I → A → A)
    (opp : ∀ i x, h i (flip i x) = - h i x)
    (F : I → A → ℂ) (same : ∀ i x, ‖F i (flip i x)‖ = ‖F i x‖)
    (readout : ∀ q : I → A,
      R ^ (∑ i, h i (q i)).natAbs * ‖∏ i, F i (q i)‖ ≤ M)
    (q : I → A) :
    R ^ (∑ i, (h i (q i)).natAbs) * ‖∏ i, F i (q i)‖ ≤ M := by
  have raw := readout (fun i => turn h flip i (q i))
  have e : (∑ i, h i (turn h flip i (q i))) =
      ((∑ i, (h i (q i)).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => face h flip opp i (q i))
  rw [e, Int.natAbs_natCast, norm_prod] at raw
  rw [norm_prod]
  simpa only [value h flip F same] using raw

end Outer
