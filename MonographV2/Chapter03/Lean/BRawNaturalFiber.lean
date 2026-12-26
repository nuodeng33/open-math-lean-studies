import BRawLocalMaps
open Polynomial
namespace MultiplicationBudget.BRawRing
open OrderedB BRowBridge BOrderedRing
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Nontrivial R] [Nontrivial S] [Algebra ℚ R] [Algebra ℚ S]
variable (φ:R→ₐ[ℚ] S)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

-- Expose precisely the forward coordinate function, avoiding reduction of its proof fields.
lemma fullEleven_val {p:R[X]} (hd:p.natDegree≤32) (j:R) (hj:p.coeff 32*j=1)
    (w:LocalizedRaw p hd j hj) :
    (fullElevenFiberLocalized p hd j hj w).val =
      (extract (normalized p j) (forwardLabels (fullRawFiber p hd j hj w.val.1).val),w.val.2) := by
  simp only [fullElevenFiberLocalized,Equiv.trans_apply,affineElevenLocalized,Equiv.coe_fn_mk,
    fullAffineFiberLocalized,centeredFiberLocalized]

/-- Composition of the true original normalized target and the actual coordinate
maps. The lemma applies to arbitrary nontrivial rational algebras. -/
theorem elevenCoordinates_natural {q:R[X]} (hq:Centered q 32)
    (x:AffineB.Labels R) (hx:AffineB.source x=q) :
    mapInput φ (extract q (forwardLabels x)) =
      extract (q.map φ.toRingHom) (forwardLabels (φ ∘ x)) := by
  have hf : AffineB.F (forwardLabels x)=q := (forwardLabels_value x).trans hx
  rw [extract_map_on_fiber φ hq _ hf]
  change extract (q.map φ.toRingHom) (φ.toRingHom ∘ forwardLabels x)=_
  rw [forwardLabels_map]
  rfl

/-- The actual original ordered raw33→11 map commutes with every
rational algebra homomorphism, preserving both localization witnesses. -/
theorem fullEleven_natural {p:R[X]} (hd:p.natDegree≤32) (j:R) (hj:p.coeff 32*j=1)
    (w:LocalizedRaw p hd j hj) :
    (fullElevenFiberLocalized (p.map φ.toRingHom) (degree_map_le φ hd) (φ j) (lead_map φ hj)
        (mapLocalizedRaw φ w)).val =
      (mapInput φ (fullElevenFiberLocalized p hd j hj w).val.1,φ (fullElevenFiberLocalized p hd j hj w).val.2) := by
  rw [fullEleven_val,fullEleven_val]
  apply Prod.ext
  · have h := elevenCoordinates_natural φ (normalized_centered hd j hj)
        (fullRawFiber p hd j hj w.val.1).val (fullRawFiber p hd j hj w.val.1).property
    rw [normalized_map φ p j,rawFiber_map φ p hd j hj _ _ w.val.1 (mapRawSolution φ w.val.1) rfl] at h
    exact h.symm
  · rfl

#print axioms mapLocalizedRaw
#print axioms mapLocalizedRows
#print axioms fullEleven_natural
end
end MultiplicationBudget.BRawRing
