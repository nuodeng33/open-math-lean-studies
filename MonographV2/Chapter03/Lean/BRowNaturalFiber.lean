import BRingNatural
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB BRawRing
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Nontrivial R] [Nontrivial S] [Algebra ℚ R] [Algebra ℚ S]
variable (φ : R →ₐ[ℚ] S)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

omit [Nontrivial R] in
lemma centered_map {Y:R[X]} {n:ℕ} (hn:0<n) (hy:Centered Y n) :
    Centered (Y.map φ.toRingHom) n := by
  have hd := (hy.monic.natDegree_map φ.toRingHom).trans hy.degree
  refine ⟨hy.monic.map _,hd,?_⟩
  rw [nextCoeff_of_natDegree_pos (hd.symm ▸ hn),hd,coeff_map,hy.prev hn,map_zero]

theorem extract_map_on_fiber {Y:R[X]} (hy:Centered Y 32) (z:AffineB.Labels R) (hz:AffineB.F z=Y) :
    mapInput φ (extract Y z)=extract (Y.map φ.toRingHom) (φ ∘ z) := by
  have hr := rows_map φ hy (extract Y z)
  rw [extract_rows hz] at hr
  have hzero : rows (Y.map φ.toRingHom) (mapInput φ (extract Y z))=0 := by
    rw [←hr]
    funext i; simp [Function.comp_apply]
  have he := recover_map φ hy (extract Y z)
  rw [recover_source hz] at he
  rw [he]
  exact (extract_clean (centered_map φ (by decide) hy) _ hzero).symm

#print axioms extract_map_on_fiber
end
end MultiplicationBudget.BRowBridge
