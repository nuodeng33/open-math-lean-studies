import BRowNaturalFiber
open Polynomial
namespace MultiplicationBudget.BRawRing
open OrderedB BRowBridge BOrderedRing
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Nontrivial R] [Nontrivial S] [Algebra ℚ R] [Algebra ℚ S]
variable (φ:R→ₐ[ℚ] S)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def mapRawSolution {p:R[X]} (w:Solutions p) : Solutions (p.map φ.toRingHom) :=
  ⟨φ ∘ w.val,by change raw (φ.toRingHom ∘ w.val)=_;rw [←raw_map φ.toRingHom,w.property]⟩

omit [Nontrivial R] [Nontrivial S] in
lemma degree_map_le {p:R[X]} (hd:p.natDegree≤32) : (p.map φ.toRingHom).natDegree≤32 :=
  natDegree_map_le.trans hd

omit [Nontrivial R] [Nontrivial S] in
lemma lead_map {p:R[X]} {j:R} (hj:p.coeff 32*j=1) : (p.map φ.toRingHom).coeff 32*φ j=1 := by
  rw [coeff_map]
  change φ.toRingHom (p.coeff 32)*φ.toRingHom j=1
  rw [←map_mul,hj,map_one]

abbrev LocalizedRaw (p:R[X]) (hd:p.natDegree≤32) (j:R) (hj:p.coeff 32*j=1) :=
  {w:Solutions p×R // AffineB.sourceGuard ((fullRawFiber p hd j hj) w.1).val*w.2=1}

def mapLocalizedRaw {p:R[X]} {hd:p.natDegree≤32} {j:R} {hj:p.coeff 32*j=1}
    (w:LocalizedRaw p hd j hj) :
    LocalizedRaw (p.map φ.toRingHom) (degree_map_le φ hd) (φ j) (lead_map φ hj) :=
  ⟨(mapRawSolution φ w.val.1,φ w.val.2),by
    dsimp only
    rw [←rawFiber_map φ p hd j hj _ _ w.val.1 (mapRawSolution φ w.val.1) rfl]
    change AffineB.sourceGuard (φ.toRingHom ∘ (fullRawFiber p hd j hj w.val.1).val) *
      φ.toRingHom w.val.2=1
    rw [←sourceGuard_map,←map_mul,w.property,map_one]⟩

abbrev LocalizedRows (q:R[X]) :=
  {w:RowInput R×R // rows q w.1=0 ∧ AffineB.h (recover q w.1)*w.2=1}

def mapLocalizedRows {q:R[X]} (hq:Centered q 32) (w:LocalizedRows q) :
    LocalizedRows (q.map φ.toRingHom) :=
  ⟨(mapInput φ w.val.1,φ w.val.2),by
      constructor
      · change rows (q.map φ.toRingHom) (mapInput φ w.val.1)=0
        rw [←rows_map φ hq,w.property.1]
        funext i;simp [Function.comp_apply]
      · change AffineB.h (recover (q.map φ.toRingHom) (mapInput φ w.val.1))*φ w.val.2=1
        rw [←recover_map φ hq]
        change AffineB.h (φ.toRingHom ∘ recover q w.val.1)*φ.toRingHom w.val.2=1
        rw [←AffineB.map_h,←map_mul,w.property.2,map_one]⟩

#print axioms mapLocalizedRaw
#print axioms mapLocalizedRows

end
end MultiplicationBudget.BRawRing
