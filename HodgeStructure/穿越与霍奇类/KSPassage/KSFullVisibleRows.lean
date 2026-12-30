import KSFullVisibleMiddle

namespace KSVisible
open KSHit KSChannel
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (grid Lift reset)
open KSSingle (move coords)
open KSBlock (doubleD defaultD oneD label entering exiting data)
open KSRidge (Diagram left right r last)
open KSSplice (firstMap lastMap cross)
open KSReadout (witnessed test sourceTest targetTest middleTest)
open KSShift (one plain two)
open KSPorts (onSupport)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable (s t k : Fin 6) (b i j : Bool) (z : V)

open KSRidge (here)
open KSLocal (Reflection)
variable (L : Diagram X Y Z)

def singles :=
  (∀ z, onSupport s z →
    (∀ i, sees beginAt (r z) (left X i z) (L.a i z)) ∧
    ∀ p i, sees (input X) (left X i z) (defaultD Y) (L.b p i z)) ∧
  (∀ z, here s t z →
    (∀ p j, sees (mid Y) (defaultD Y) (right s t Z j z) (L.c p j z)) ∧
    ∀ j, sees (output Z) (right s t Z j z) (last s t z) (L.d j z))

def allProducts (u : Bool → Bool → Fin 6) :=
  (∀ p i z, onSupport s z → sees beginAt (r z) (defaultD Y) (L.start p i z)) ∧
  (∀ i j p z, here s (u i j) z →
    sees (input X) (left X i z) (right s t Z j z) (L.path i j p z)) ∧
  (∀ p j z, here s t z →
    sees (mid Y) (defaultD Y) (last s t z) (L.close p j z))

theorem factors (u : Bool → Bool → Fin 6) (h : allProducts s t L u)
    (v : Diagram.maps s t L) (e : degree L) : singles s t L := by
  obtain ⟨a,b,c,d⟩ := v
  constructor
  · intro z q
    have r (p i : Bool) := KSHit.factors (a i z) (b p i z) (e.1 i z) (h.1 p i z q)
    exact ⟨fun i => (r false i).1,fun p i => (r p i).2⟩
  intro z q
  have r (p j : Bool) := KSHit.factors (c p j z) (d j z) (e.2.2.1 p j z) (h.2.2 p j z q)
  exact ⟨fun p j => (r p j).1,fun j => (r false j).2⟩

end
end KSVisible