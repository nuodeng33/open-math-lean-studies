module

public import AQuadricTransfer.MapInput
public import AResultantGeneric.ActualAxisOpen
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Generic count after field extension; in particular real parameters are
complexified before counting the actual four original residual rows. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricTransfer
open AQuadric AQuadricParam AResultant.Generic
noncomputable section

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

theorem complexified_count [IsAlgClosed L] (φ : K →+* L) (d : Input K)
    (hop : specialize d actualFullOpen ≠ 0) :
    Nat.card {x : Point L // (mapInput φ d).system x} = 22 :=
  actualFullOpen_count (mapInput φ d) (principal_nonzero_mapInput φ d actualFullOpen hop)

theorem real_complexified_count (d : Input ℝ) (hop : specialize d actualFullOpen ≠ 0) :
    Nat.card {x : Point ℂ // (mapInput (algebraMap ℝ ℂ) d).system x} = 22 :=
  complexified_count (algebraMap ℝ ℂ) d hop

/-- Every independently infinite-sided box of real labels contains a point
at which the complexified four high equations have precisely 22 solutions.
In particular one may choose the κ coordinate inside a positive interval. -/
theorem real_box_complexified_count (s : Label → Set ℝ) (hs : ∀ i,(s i).Infinite) :
    ∃ d : Input ℝ, value d ∈ Set.pi Set.univ s ∧ specialize d actualFullOpen ≠ 0 ∧
      Nat.card {x : Point ℂ // (mapInput (algebraMap ℝ ℂ) d).system x} = 22 := by
  obtain ⟨d,hd,ho⟩ := actualFullOpen_meets_box s hs
  exact ⟨d,hd,ho,real_complexified_count d ho⟩

end
end MultiplicationBudget.AQuadricTransfer
