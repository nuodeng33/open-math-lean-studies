module

public import LogRank.RiverRelative

/-! A lower bound for the actual mean squared error of a proposed sign readout. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.River

open Finset Real
open scoped Classical
open Matrix Moment Angle Compression Equinox
variable {X Y H J Z W : Type} [Fintype H] [Fintype J] [Fintype Z] [Fintype W]
  {f : X → Y → Bool} {U : Finset X} {T : Finset Y}
  {x : X → H → ℝ} {y : Y → H → ℝ} {L c a b ε η : ℝ}
  {m n k r : ℕ}


def cells (U : Finset X) (T : Finset Y) (z : X → Y → ℝ) :=
  Moment.avg U (fun i => Moment.avg T (fun j => z i j))

theorem cells_const (hu : U.Nonempty) (ht : T.Nonempty) (a : ℝ) :
    cells U T (fun _ _ => a) = a := by simp only [cells,avg_const ht,avg_const hu]

theorem linear (U : Finset X) (T : Finset Y) (a b : ℝ) (g h : X → Y → ℝ) :
    cells U T (fun i j => a*g i j+b*h i j) = a*cells U T g + b*cells U T h := by
  simp only [cells,avg_add,avg_mul]

theorem square_error (hu : U.Nonempty) (ht : T.Nonempty)
    (ha : 0 < a) (ha' : a ≤ 1) (z : X → Y → ℝ)
    (hz : cells U T (fun i j => (z i j)^2) ≤ a^2) (f : X → Y → Bool) :
    (1-a)^2 ≤ cells U T (fun i j => (Paths.signed f i j - z i j)^2) := by
  have h : cells U T (fun _ _ => a*(1-a)) ≤
      cells U T (fun i j => a*(Paths.signed f i j - z i j)^2 + (1-a)*(z i j)^2) := by
    apply avg_mono
    intro i _
    apply avg_mono
    intro j _
    have he : (Paths.signed f i j)^2 = 1 := by
      cases he : f i j <;> norm_num [Paths.signed,he]
    linarith only [sq_nonneg (a*Paths.signed f i j-z i j),
      congrArg (fun t => a^2*t) he,congrArg (fun t => a*t) he]
  rw [cells_const hu ht,linear] at h
  apply le_of_mul_le_mul_left _ ha
  linarith only [h,mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ha')]

end LogRank.River
