module

public import StagesB.Specialize

/-! All three stages specialize under any coefficient homomorphism.
Division by the sign parameter has been replaced by a polynomial shift. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Labels R)

lemma map_lift (c : Level) :
    (mapRingHom f) ∘ lift c x = lift c (f ∘ x) := by
  funext i
  simp [lift]

lemma map_raw (j : Fin 31) : (rawOne x j).map f = rawOne (f ∘ x) j := by
  have h := map_F (mapRingHom f) (lift src₁ x)
  rw [map_lift] at h
  have e := congrArg (fun p : S[X][X] => p.coeff j.val) h
  simp only [coeff_map,coe_mapRingHom] at e
  exact e

lemma map_G : f ∘ G₀ x = G₀ (f ∘ x) := by
  funext j
  rw [Function.comp_apply,G₀,G₀,←map_raw,coeff_map]

lemma map_H : f ∘ H x = H (f ∘ x) := by
  funext j
  have e := congrFun (map_G (mapRingHom f) (lift src₂ x)) j
  rw [map_lift,Function.comp_apply,coe_mapRingHom] at e
  rw [Function.comp_apply,H,H,←e,coeff_map]

lemma map_strip (p : R[X]) (j : ℕ) : (strip j p).map f = strip j (p.map f) := by
  ext i
  rw [strip,strip]
  split
  · rfl
  rw [coeff_map,coeff_divX,coeff_divX,coeff_map]

lemma map_family₁ (j : Fin 31) : (family₁ x j).map f = family₁ (f ∘ x) j := by
  rw [family₁,family₁,map_strip,map_raw]

lemma map_family₂ (j : Fin 31) : (family₂ x j).map f = family₂ (f ∘ x) j := by
  have e := congrFun (map_G (mapRingHom f) (lift src₂ x)) j
  rw [map_lift,Function.comp_apply,coe_mapRingHom] at e
  rw [family₂,family₂,map_strip,e]

end
end MultiplicationBudget.StagesB
