import ConeActionForms
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace ConeAction

open MeasureTheory

structure Density (X : Type*) where
  χ : X → ℝ
  dχ : X → ℝ
  ω : X → ℝ
  w : X → ℝ
  cutoff : ∀ x, χ x ≤ 1
  decreasing : ∀ x, dχ x ≤ 0
  tame : ∀ x, 0 ≤ ω x
  plane : ∀ x, 0 ≤ w x

variable {X : Type*}

noncomputable def loss (f : Density X) (x : X) : ℝ :=
  defect (f.χ x) (f.dχ x) (f.ω x) (f.w x)

noncomputable def collar (χ dχ ω r a b s : X → ℝ) (hχ : ∀ x, χ x ≤ 1)
    (hd : ∀ x, dχ x ≤ 0) (ho : ∀ x, 0 ≤ ω x) (hs : ∀ x, 0 < s x) :
    Density X where
  χ := χ
  dχ := dχ
  ω := ω
  w := fun x => wedge (r x * a x, -(r x * b x) / s x) (r x * b x, r x * a x * s x)
  cutoff := hχ
  decreasing := hd
  tame := ho
  plane x := adapted _ _ _ _ (hs x)

theorem loss_ge_zero (f : Density X) : 0 ≤ loss f :=
  fun x => semipos (f.plane x) (f.decreasing x) (f.cutoff x) (f.tame x)

theorem active_subset (f : Density X) :
    {x | f.χ x < 1 ∧ 0 < f.ω x} ⊆ Function.support (loss f) := by
  rintro x ⟨h, hx⟩
  exact ne_of_gt (strict_exit (f.plane x) (f.decreasing x) h hx)

end ConeAction
