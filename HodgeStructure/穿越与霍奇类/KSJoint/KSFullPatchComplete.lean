import KSFullPatchArrows

namespace KSPatch
open KSSeed KSOuter Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped KSOuter.Atlas

def localChart (b : Bool) (k : Fin 6) (p : D) : Prop :=
  ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,V) ω (coordinates b k p) p ∧
  ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,W) ω (sectionAt b k p) ∧
  coordinates b k p p = 0 ∧ sectionAt b k p 0 = p ∧
  (∀ᶠ x in 𝓝 p, sectionAt b k p (coordinates b k p x) = x) ∧
  (∀ᶠ z in 𝓝 0, coordinates b k p (sectionAt b k p z) = z)

def ideals (b : Bool) (k : Fin 6) (p : D) :=
  ∀ {F}, ∀ a : KSGerm.good F,
    (KSKoszul.ideal KSGerm.f (KSGerm.mk a) ↔ zeroOn b k p F (firstSheet b k)) ∧
    (KSKoszul.ideal KSGerm.g (KSGerm.mk a) ↔ zeroOn b k p F (secondSheet b k)) ∧
    (KSKoszul.combined KSGerm.f KSGerm.g (KSGerm.mk a) ↔
      zeroOn b k p F (firstSheet b k ∩ secondSheet b k))

theorem chart (b : Bool) (k : Fin 6) (p : D) : localChart b k p :=
  ⟨localAnalytic b k p,sectionAnalytic b k p,localCentre b k p,sectionCentre b k p,
   roundDomain b k p,roundChart b k p⟩

theorem all (b : Bool) (k : Fin 6) (p : D)
    (h : p ∈ firstSheet b k ∩ secondSheet b k) :
    localChart b k p ∧ ideals b k p ∧
    (∀ z, values (physical b k p) z = tuple (onBase b (onSlice b k p z))) ∧
    (∀ z,
      let x := onSlice b k p z
      let term := values (physical b k p) z
      ambientRow b 0 x = vector term ∧
      ambientRow b 1 x ∘ rotated = vector term.alternate ∧
      ∀ i, (ambientRow b (single i) x 0,ambientRow b (single i) x 1) = pairAt term i) ∧
    (∀ u v, ∃ A : KSCov.Coeff,
      A.read = (source b u).θ v ∧
      ∀ᶠ z in 𝓝 (0:V), op (A.fn z) = intertwiners b v u z) ∧
    holds b p k ∧ (k=4 → exits b p) ∧ (k=5 → arrives b p) := by
  have a := (crossing b k p).mpr h
  refine ⟨chart _ _ _,?_,physicalValue _ _ _,interpolated _ _ _,underChange b,
      everywhere _ _ _ h,?_,?_⟩
  · intro F e
    exact ⟨firstIdeal _ _ _ a e,secondIdeal _ _ _ a e,bothIdeal _ _ _ a e⟩
  · rintro rfl
    exact exitArrows _ _ h
  rintro rfl
  exact arrivalArrows _ _ h

theorem zeroOnSheets (b : Bool) (k : Fin 6) :
    Atlas.project (0:W) ∈ firstSheet b k ∩ secondSheet b k := by
  apply (crossing b k _).mp
  rw [descends,transformZero]
  rw [onCrossing]
  have e : Atlas.project (0:W) = 0 := funext fun _ => map_zero quotient
  rw [e]
  have a := additive k (0:D) 0
  rw [zero_add,left_eq_add] at a
  rw [a]
  exact ⟨rfl,rfl⟩

theorem atOrigin (b : Bool) (k : Fin 6) : holds b (Atlas.project (0:W)) k :=
  everywhere b _ k (zeroOnSheets b k)

end
end KSPatch