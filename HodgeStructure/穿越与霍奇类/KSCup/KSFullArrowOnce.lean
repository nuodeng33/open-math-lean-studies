import KSFullArrowInputs

namespace KSArrow
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
open KSDeck (Γ V Slot PairFibre FourFibre slots reversing compare reversal gauge step)
variable (L : LatticeMap)
open KSUnary (Arrow Coef pair realizes ProductRule)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
variable {T : KSDeck.System A} {b : Bool} {F : V → A}

theorem present (u : Realization T b F) (e : F 0 ≠ 0) :
    (pair T.data b).nonzero u.val.a :=
  KSUnary.detected _ _ u.property e

theorem entered (k : Fin 6) (p i b : Bool) (u : In L k p i b)
    (e : enter L k p i 0 ≠ 0) : (pair (before L k p i).data b).nonzero u.val.a :=
  present u e

theorem leftPresent (i j p : Bool) :
    KSDeck.via L (slots (Reflection.which i j)) p i j 0 ≠ 0 := by
  cases p
  · exact KSDeck.viaNZ _ _ _
  rw [←KSDeck.viaEq L i j 0 KSDeck.planeZero]
  exact KSDeck.viaNZ _ _ _

theorem firstPresent (p i : Bool) : KSDeck.source L (slots 4) p i 0 ≠ 0 := by
  cases i
  · exact (reversing L 0).unitSource _ _ 0
  rw [←KSDeck.sourceEq L p 0 KSDeck.planeZero]
  exact (reversing L 0).unitSource _ _ 0

theorem lastPresent (p i : Bool) : KSDeck.target L (slots 5) p i 0 ≠ 0 := by
  cases i
  · exact KSDeck.targetNZ _ _
  rw [←KSDeck.targetEq L p 0 KSDeck.planeZero]
  exact KSDeck.targetNZ _ _

variable {B : Type} [AddCommGroup B] [Module ℂ B]
variable {C : Type} [AddCommGroup C] [Module ℂ C]

omit [FiniteDimensional ℂ A] in
theorem separate (P : A →ₗ[ℂ] B →ₗ[ℂ] C) {a : A} {b : B} (h : P a b ≠ 0) :
    a≠0 ∧ b≠0 := by
  constructor
  · rintro rfl; exact h (by simp)
  rintro rfl; exact h (by simp)

end
end KSArrow