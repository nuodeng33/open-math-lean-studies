import BRawMapFrames
open Polynomial
namespace MultiplicationBudget.BRawRing
open OrderedB
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S]
variable (f : R →+* S)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

lemma parse_map (w:Slots R) : mapData f (parse w)=parse (f ∘ w) := rfl
lemma write_map (d:Data R) : write (mapData f d)=f ∘ write d := by
  funext i;fin_cases i <;> rfl

lemma rescale_map (c:R) (d:Data R) : mapData f (Data.rescale c d)=Data.rescale (f c) (mapData f d) := by
  simp [mapData,Data.rescale,map7,map6,map5,map4,map3,map2,smul_eq_mul]

variable [Nontrivial R] [Nontrivial S]
theorem action_map (h c j:R) (hc:c*j=1) (w:Slots R) (hc':f c*f j=1) :
    f ∘ action h c j hc w=action (f h) (f c) (f j) hc' (f ∘ w) := by
  change f ∘ write (Data.rescale c (Data.slide h (parse w))) =
    write (Data.rescale (f c) (Data.slide (f h) (parse (f ∘ w))))
  rw [←write_map,rescale_map,Data.slide_map,parse_map]

omit [Nontrivial R] [Nontrivial S] in
lemma centeredRead_map (w:Slots R) : f ∘ centeredRead w=centeredRead (f ∘ w) := by
  funext i;fin_cases i <;> rfl

omit [Nontrivial R] [Nontrivial S] in
lemma raw_map (w:Slots R) : (raw w).map f=raw (f ∘ w) := by
  rw [←value_raw,Data.value_map,parse_map,value_raw]

variable [Algebra ℚ R] [Algebra ℚ S]
variable (φ:R→ₐ[ℚ] S)

omit [Nontrivial R] [Nontrivial S] in
lemma offset_map (p:R[X]) (j:R) :
    φ (offset p j)=offset (p.map φ.toRingHom) (φ j) := by
  simp [offset,thirtySecond,coeff_map]
omit [Nontrivial R] [Nontrivial S] in
lemma normalized_map (p:R[X]) (j:R) :
    (normalized p j).map φ.toRingHom=normalized (p.map φ.toRingHom) (φ j) := by
  unfold normalized
  simp [smul_eq_C_mul,offset_map]

theorem rawFiber_map (p:R[X]) (hd:p.natDegree≤32) (j:R) (hj:p.coeff 32*j=1)
    (hd':(p.map φ.toRingHom).natDegree≤32) (hj':(p.map φ.toRingHom).coeff 32*φ j=1)
    (w:Solutions p) (w':Solutions (p.map φ.toRingHom)) (hw:w'.val=φ ∘ w.val) :
    φ ∘ (fullRawFiber p hd j hj w).val =
    (fullRawFiber (p.map φ.toRingHom) hd' (φ j) hj' w').val := by
  change φ ∘ centeredRead (action (offset p j) j (p.coeff 32) _ w.val) =
    centeredRead (action (offset (p.map φ.toRingHom) (φ j)) (φ j) ((p.map φ.toRingHom).coeff 32) _ w'.val)
  change φ.toRingHom ∘ centeredRead (action (offset p j) j (p.coeff 32) _ w.val) = _
  rw [centeredRead_map,action_map φ.toRingHom _ _ _ (by rw [mul_comm,hj]) _ (by
    change φ j*φ (p.coeff 32)=1
    rw [←map_mul,mul_comm,hj,map_one])]
  rw [show φ.toRingHom (offset p j)=_ from offset_map φ p j]
  change centeredRead (write (Data.rescale (φ j) (Data.slide (offset (p.map φ.toRingHom) (φ j)) (parse (φ ∘ w.val))))) =
    centeredRead (write (Data.rescale (φ j) (Data.slide (offset (p.map φ.toRingHom) (φ j)) (parse w'.val))))
  rw [hw]

#print axioms action_map
#print axioms rawFiber_map
end
end MultiplicationBudget.BRawRing
