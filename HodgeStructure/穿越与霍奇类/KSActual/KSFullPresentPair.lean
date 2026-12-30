import KSFullPresentExact

namespace KSPresent
open CategoryTheory CategoryTheory.Limits Filter Topology KSProjection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap surface)
open KSSite (Sheaves)
open KSBundle (Bundle geometric)
open KSValuation (atLift)
open KSConvey (Ambient vertex)
open KSProbe (seen inspect)
open scoped KSProbe KSSite
variable {W : Type} [AddCommGroup W] [Module ℂ W] {G : KSTranslate.Transport W}
    {H : Set V} {k : Fin 6} {p : V}
open KSTurning (Twist)
open KSCarrier (Objects Arrows opening crossing closing)
open KSReframe (simple)
variable {τ : Twist} {s t : Fin 6} {u : Bool → Bool → Fin 6} {U : Objects Ambient}
    {x : Arrows U}


open KSUntie (family twistFor)
open KSLocal (Reflection)

def fullLeft (x : Arrows (family false)) := sharp (twistFor false) 4 5 Reflection.which x
def fullRight (y : Arrows (family true)) := sharp (twistFor true) 5 4 KSVisible.swap y

theorem both : (∃ x, fullLeft x) ∧ ∃ y, fullRight y := by
  obtain ⟨x,h⟩ := KSUntie.actual.2 false
  obtain ⟨y,g⟩ := KSUntie.actual.2 true
  exact ⟨⟨x,test h (forward _ _) KSProbe.forward⟩,⟨y,test g (backward _ _) KSProbe.backward⟩⟩

end
end KSPresent