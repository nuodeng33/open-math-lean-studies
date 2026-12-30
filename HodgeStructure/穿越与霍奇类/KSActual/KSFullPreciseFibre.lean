import KSFullPreciseBoundary

namespace KSPrecise
open CategoryTheory CochainComplex.HomComplex KSPin KSJet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRegular (Model simple)
open KSTranslate (Transport intertwines)
open KSLevel (Weight)
open KSDown (Stage)
open KSConductor (identify)
open KSValuation (atLift)
open scoped KSProbe KSSite
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {T : Model N} {A : Weight M} {B : Weight N} {X : V → M →+ M} {Y : V → N →+ N}
    {F : Transport M} {G : Transport N}
    (k : Fin 6) (p : V) (a : Stage (simple M) A X F) (b : Stage T B Y G)
    {f : V → M →+ N} (m : KSSections.Map (simple M) T A B 1 f) (n : intertwines F G f)
    (e : ∀ z, KSLane.signed (X z) (Y z) (f z))

theorem single {d : ℤ} (c : KSBlade.bounded A d)
    (h : KSHit.sees A (X p) (Y p) (f p)) :
    KSProbe.seen k p (KSWorld.edge k a b m n e) := by
  apply KSProbe.detects (atLift k p) (identify k p a) (identify k p b)
    (KSSite.cycle k a b m n e) (KSJet.cycle a.space b.space m e p)
  · intro i
    exact KSConductor.naturality k p a b m n (show i+1=i+1 from rfl)
  exact nonzero b.space a.space m e c h

end
end KSPrecise