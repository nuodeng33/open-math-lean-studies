import KSFullProbeStalk

namespace KSProbe
open CategoryTheory CategoryTheory.Limits KSDown KSSite KSValuation KSConductor
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport intertwines)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {i j d : ℤ}

open KSStem (coefficient down)
open KSPin (piece R)
variable (k : Fin 6) (p : V) (a : Stage S A X F) (b : Stage T B Y G)

open CochainComplex.HomComplex
variable {Z : V → P →+ P} {H : Transport P}
    (c : Stage U C Z H) {f : V → M →+ N} {g : V → N →+ P}
    (m : KSSections.Map S T A B 1 f) (n : intertwines F G f)
    (e : ∀ z, KSLane.signed (X z) (Y z) (f z))
    (r : KSSections.Map T U B C 1 g) (t : intertwines G H g)
    (v : ∀ z, KSLane.signed (Y z) (Z z) (g z))


theorem fromPath (h : KSJet.two a.space b.space c.space m e r v p ≠ 0) :
    seen k p (KSWorld.path k a b c m n e r t v) := by
  rw [KSWorld.sequence]
  rw [KSJet.identified] at h
  exact detects (atLift k p) (identify k p a) (identify k p c) _ _
    (intertwine k p a b c m n e r t v) h

variable {D : KSConvey.Ambient} {l : ℤ}

theorem fromSource (u : ShiftedHom (DerivedCategory.Q.obj (object k a)) D l)
    (h : seen k p u) : ∃ j, KSLocus.lives k a p j := by
  by_contra e'
  have g := not_exists.mp e'
  exact source _ _ u h (off (atLift k p) fun i => Classical.byContradiction (g i))

theorem toTarget (u : ShiftedHom D (DerivedCategory.Q.obj (object k a)) l)
    (h : seen k p u) : ∃ j, KSLocus.lives k a p j := by
  by_contra e'
  have g := not_exists.mp e'
  exact target _ _ u h (off (atLift k p) fun i => Classical.byContradiction (g i))

end
end KSProbe