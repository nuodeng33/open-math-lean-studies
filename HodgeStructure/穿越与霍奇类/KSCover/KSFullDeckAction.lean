import KSFullDeckShift

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

variable {A : Type} [AddCommGroup A] [Module ℂ A]

structure Data (A : Type) [AddCommGroup A] [Module ℂ A] where
  frame : Γ → V → A →ₗ[ℂ] A
  regular : ∀ a m, reg (fun z => frame a z m)
  zero : ∀ z m, frame 0 z m = m
  combine : ∀ a b z m, frame a z (frame b (shift a z) m) = frame (a+b) z m

namespace Data
variable [FiniteDimensional ℂ A] (T : Data A)

def move (a : Γ) : Sec A →+ Sec A where
  toFun F := ⟨fun z => T.frame a z (F.val (shift a z)),
    variableApply _ (T.regular a) (pre (analytic F) (shiftAnalytic a))⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem moveValue (a : Γ) (F : Sec A) (z : V) :
    (T.move a F).val z = T.frame a z (F.val (shift a z)) := rfl

theorem moveZero (F : Sec A) : T.move 0 F = F := by
  apply Subtype.ext
  funext z
  rw [moveValue,T.zero,shiftZero]

theorem successive (a b : Γ) (F : Sec A) : T.move a (T.move b F) = T.move (a+b) F := by
  apply Subtype.ext
  funext z
  rw [moveValue,moveValue,moveValue,T.combine,shiftPlus]

theorem normalAction (a : Γ) (i : I) (e : i.val < 4) (F : Sec A) :
    T.move a (X i • F) = X i • T.move a F := by
  apply Subtype.ext
  funext z
  change T.frame a z (shift a z i • F.val (shift a z)) = z i • T.frame a z _
  rw [axes i e,map_smul]

open KSKoszul

def lifted (a : Γ) (u : Both (Sec A)) : Both (Sec A) :=
  fun i j => T.move a (u i j)

theorem vertical (a : Γ) (u : Both (Sec A)) :
    product f g (T.lifted a u) = T.lifted a (product f g u) := by
  have h₀ := T.normalAction a 0 (by decide)
  have h₁ := T.normalAction a 1 (by decide)
  have h₂ := T.normalAction a 2 (by decide)
  have h₃ := T.normalAction a 3 (by decide)
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [product,D,lifted,Matrix.vecHead,Matrix.vecTail,f,g,h₀,h₁,h₂,h₃]

theorem preserves (a : Γ) (u : Both (Sec A)) {n : ℕ} (h : Pure n u) :
    Pure n (T.lifted a u) := by
  funext i j
  rw [part]
  split
  · rfl
  rename_i e
  rw [lifted,h.vanish e,map_zero]

end Data

end
end KSDeck