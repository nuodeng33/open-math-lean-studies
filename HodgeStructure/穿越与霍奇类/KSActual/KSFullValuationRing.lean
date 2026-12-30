import KSFullSiteSame

namespace KSValuation
open CategoryTheory Opposite KSProjection KSInvariant KSSite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSStem (coefficient)
open KSPin (R)
open TopCat.Presheaf (stalk germ)
variable (k : Fin 6) (p : V) {Ω Ψ : Domain}

abbrev Scalar (y : space) := ↥(stalk KSSite.analytic.obj y)

def germRing (h : planeMap k p ∈ Ω) : functions Ω →+* Scalar (planeMap k p) :=
  (germ functionsOn Ω (planeMap k p) h).hom

theorem restriction (e : Ω ≤ Ψ) (h : planeMap k p ∈ Ω) (x : functions Ψ) :
    germRing k p h (cut e x)=germRing k p (e h) x :=
  TopCat.Presheaf.germ_res_apply functionsOn (homOfLE e) _ h x

theorem existsMap :
    ∃! f : R p →+* Scalar (planeMap k p),
      ∀ {Ω : Domain} (h : planeMap k p ∈ Ω) (x : functions Ω),
      f (coefficient k h x)=germRing k p h x :=
  KSStem.ringColimit k p (fun h => germRing k p h) (fun e => restriction k p e)

def scalar : R p →+* Scalar (planeMap k p) := Classical.choose (existsMap k p).exists

theorem germRingEq (h : planeMap k p ∈ Ω) (x : functions Ω) :
    scalar k p (coefficient k h x)=germRing k p h x :=
  Classical.choose_spec (existsMap k p).exists h x

theorem scalarInjects : Function.Injective (scalar k p) := by
  intro a b
  obtain ⟨Ω,h,x,y,rfl,rfl⟩ := KSStem.both k a b
  rw [germRingEq,germRingEq]
  intro e
  obtain ⟨L,t,i,j,r⟩ := TopCat.Presheaf.germ_eq functionsOn (planeMap k p) h h x y e
  exact (KSStem.scalarEqual k h h x y).mpr ⟨L,i.le,j.le,t,r⟩

theorem scalarSurjects : Function.Surjective (scalar k p) := by
  intro x
  obtain ⟨Ω,h,f,rfl⟩ := TopCat.Presheaf.exists_germ_eq functionsOn x
  exact ⟨coefficient k h f,germRingEq k p h f⟩

def scalarIso : R p ≃+* Scalar (planeMap k p) :=
  RingEquiv.ofBijective (scalar k p) ⟨scalarInjects k p,scalarSurjects k p⟩

end
end KSValuation