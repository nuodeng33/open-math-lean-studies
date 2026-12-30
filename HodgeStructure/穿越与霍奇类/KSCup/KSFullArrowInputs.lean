import KSFullArrowMovement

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

abbrev Realization (T : KSDeck.System A) (b : Bool) (F : V → A) :=
  {x : Arrow (pair T.data b) // realizes T.data b F x}

theorem choose (T : KSDeck.System A) (b : Bool) (F : V → A) (p : KSDeck.reg F)
    (q : ∀ a z, KSReframe.normal b z → T.U a z (F z)=F (KSDeck.shift a z)) :
    Nonempty (Realization T b F) := by
  obtain ⟨x,h⟩ := KSUnary.chooseArrow T.data b F p (by
    intro a z k
    rw [←q a z k]
    exact LinearEquiv.symm_apply_apply _ _)
  exact ⟨x,h⟩

abbrev In (k : Fin 6) (p i b : Bool) := Realization (before L k p i) b (enter L k p i)
abbrev Out (k : Fin 6) (p i b : Bool) := Realization (after L k p i) b (leave L k p i)
abbrev Start (i : Bool) :=
  Realization (KSDeck.incoming L (slots 4) i) (!i) (start L i)
abbrev Finish (i : Bool) := Realization (terminal L i) (!i) finish

theorem inLift (k : Fin 6) (p i b : Bool) (e : slotAt k b=KSCov.first i) :
    Nonempty (In L k p i b) :=
  choose _ _ _ (KSDeck.operator _ fun x => KSDeck.entering _ _ _ _ (KSDeck.const x))
    (entrance L k p i b e)

theorem outLift (k : Fin 6) (p i b : Bool) (e : slotAt k b=KSCov.lastAt i) :
    Nonempty (Out L k p i b) :=
  choose _ _ _ (KSDeck.operator _ fun x => KSDeck.leaving _ _ _ _ (KSDeck.const x))
    (departure L k p i b e)

theorem fromLift (i : Bool) : Nonempty (Start L i) :=
  choose _ _ _ (KSDeck.starting L _ _) (beginning L i)

theorem toLift (i : Bool) : Nonempty (Finish L i) :=
  choose _ _ _ (KSDeck.const _) (completion L i)

end
end KSArrow