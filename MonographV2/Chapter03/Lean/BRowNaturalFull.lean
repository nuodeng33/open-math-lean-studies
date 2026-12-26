import BRowNatural
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Nontrivial R] [Algebra ℚ R] [Algebra ℚ S]
variable (φ : R →ₐ[ℚ] S)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

lemma secV_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (secV Y w).map φ.toRingHom=secV (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold secV
  rw [v_map φ (section_center Y w),sectionT_map φ hy]
lemma secW_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (secW Y w).map φ.toRingHom=secW (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold secW
  rw [w_map φ hy (section_center Y w),sectionT_map φ hy]
omit [Nontrivial R] in
lemma wbar_map (V W:R[X]) :
    (wbar V W).map φ.toRingHom=wbar (V.map φ.toRingHom) (W.map φ.toRingHom) := by
  simp [wbar,coeff_map]
lemma secC_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (secC Y w).map φ.toRingHom=secC (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold secC cFactor lowCorr
  simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,map_C,wbar_map,
    secV_map φ hy,secW_map φ hy,mapInput]
  rfl
lemma secD_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (secD Y w).map φ.toRingHom=secD (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold secD dFactor
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,
    sectionT_map φ hy,secW_map φ hy,mapInput]
  rfl
lemma secQuot_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (secQuot Y w).map φ.toRingHom=secQuot (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold secQuot
  rw [map_divByMonic _ (secD_center hy w).monic,secD_map φ hy]
lemma secLast_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (secLast Y w).map φ.toRingHom=secLast (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold secLast
  rw [map_divByMonic _ (secC_center hy w).monic,secQuot_map φ hy,secC_map φ hy]
lemma secS_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (secS Y w).map φ.toRingHom=secS (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold secS
  rw [map_modByMonic _ (secC_center hy w).monic,secQuot_map φ hy,secC_map φ hy]
lemma secR_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (secR Y w).map φ.toRingHom=secR (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold secR
  rw [map_modByMonic _ (secD_center hy w).monic,secD_map φ hy]
lemma secU_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (secU Y w).map φ.toRingHom=secU (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold secU
  simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,secLast_map φ hy,secD_map φ hy,secC_map φ hy,mapInput]
  rfl
lemma secBeta_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    φ (secBeta Y w)=secBeta (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold secBeta
  have hc:=congrArg (fun p:S[X]=>p.coeff 8) (secR_map φ hy w)
  simpa [coeff_map] using hc
lemma secRsub_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (secRsub Y w).map φ.toRingHom=secRsub (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold secRsub
  simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,secR_map φ hy,secC_map φ hy]
  rw [show φ.toRingHom (secBeta Y w)=_ from secBeta_map φ hy w]
omit [Nontrivial R] in
lemma spillS_map (p:R[X]) : (spillS p).map φ.toRingHom=spillS (p.map φ.toRingHom) := by
  simp [spillS,coeff_map]
omit [Nontrivial R] in
lemma spillR_map (p:R[X]) : (spillR p).map φ.toRingHom=spillR (p.map φ.toRingHom) := by
  simp [spillR,coeff_map]
lemma secTerm_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (secTerm Y w).map φ.toRingHom=secTerm (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold secTerm
  rw [Polynomial.map_sub,spillS_map,secS_map φ hy]
lemma secLow_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (secLow Y w).map φ.toRingHom=secLow (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold secLow
  rw [Polynomial.map_sub,spillR_map,secRsub_map φ hy]

theorem rows_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    φ ∘ rows Y w=rows (Y.map φ.toRingHom) (mapInput φ w) := by
  funext i
  unfold rows
  rw [←secS_map φ hy,←secRsub_map φ hy]
  fin_cases i <;> simp [Function.comp_apply,coeff_map]

omit [Nontrivial R] in
lemma pack_map (U V D L T :R[X]) (x β:R) :
    φ ∘ pack U V x D L β T =
    pack (U.map φ.toRingHom) (V.map φ.toRingHom) (φ x)
      (D.map φ.toRingHom) (L.map φ.toRingHom) (φ β) (T.map φ.toRingHom) := by
  funext i
  fin_cases i <;> simp [pack,Function.comp_apply,coeff_map]

/-- Exact reconstruction morphism, not just a bijection on field-valued points. -/
theorem recover_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    φ ∘ recover Y w=recover (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold recover
  rw [pack_map,secC_map φ hy,secD_map φ hy,secU_map φ hy,secTerm_map φ hy,
    secBeta_map φ hy,secLow_map φ hy]
  rfl

#print axioms recover_map
#print axioms rows_map
end
end MultiplicationBudget.BRowBridge
