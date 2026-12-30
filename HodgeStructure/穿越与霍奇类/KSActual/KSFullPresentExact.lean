import KSFullPresentEnvelope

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


def singles (τ : Twist) (s t : Fin 6) {U : Objects Ambient} (x : Arrows U) :=
  (∀ p i, seen s p (x.α i) ↔ planeMap s (τ.axis.f p) ∈ surface s) ∧
  (∀ p r i, seen s p (x.β r i) ↔ simple s i (planeMap s (τ.axis.f p))) ∧
  (∀ p r j, seen s p (x.γ r j) ↔ simple t j (planeMap s (τ.axis.f p))) ∧
  ∀ p j, seen s p (x.δ j) ↔ planeMap s (τ.axis.f p) ∈ surface t

def doubles (τ : Twist) (s t : Fin 6) (u : Bool → Bool → Fin 6)
    {U : Objects Ambient} (x : Arrows U) :=
  (∀ p r i, seen s p (opening x r i) ↔ planeMap s (τ.axis.f p) ∈ surface s) ∧
  (∀ p i j r, seen s p (crossing x i j r) ↔ planeMap s (τ.axis.f p) ∈ surface (u i j)) ∧
  (∀ p r j, seen s p (closing x r j) ↔ planeMap s (τ.axis.f p) ∈ surface t)

def sharp (τ : Twist) (s t : Fin 6) (u : Bool → Bool → Fin 6)
    {U : Objects Ambient} (x : Arrows U) :=
  KSCarrier.verified x ∧ doubles τ s t u x ∧ singles τ s t x

theorem test (a : KSPhysical.Effective τ s t u x)
    (b : Envelope τ s t U) (e : KSProbe.intersections s t u) : sharp τ s t u x := by
  obtain ⟨w,⟨l,m,r⟩,f,g,q,h⟩ := a
  refine ⟨w,⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact fun p d i => ⟨fun y => b.a p (KSProbe.source _ _ _ y),l p d i⟩
  · exact fun p i j d => ⟨fun y => e i j _ (b.b i p (KSProbe.source _ _ _ y))
      (b.c j p (KSProbe.target _ _ _ y)),m p i j d⟩
  · exact fun p d j => ⟨fun y => b.d p (KSProbe.target _ _ _ y),r p d j⟩
  · exact fun p i => ⟨fun y => b.a p (KSProbe.source _ _ _ y),f p i⟩
  · exact fun p d i => ⟨fun y => b.b i p (KSProbe.source _ _ _ y),g p d i⟩
  · exact fun p d j => ⟨fun y => b.c j p (KSProbe.target _ _ _ y),q p d j⟩
  exact fun p j => ⟨fun y => b.d p (KSProbe.target _ _ _ y),h p j⟩

end
end KSPresent