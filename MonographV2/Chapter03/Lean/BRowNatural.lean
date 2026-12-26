import BRawEleven
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Nontrivial R] [Algebra ℚ R] [Algebra ℚ S]
variable (φ : R →ₐ[ℚ] S)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def mapInput (w:RowInput R) : RowInput S :=
 ⟨φ w.a,φ w.b,φ w.d,φ w.f,φ w.g,φ w.x,φ w.t,φ w.u,φ w.c,φ w.s,φ w.r⟩

omit [Nontrivial R] in
@[simp] lemma third_map (x:R) : φ (third x)=third (φ x) := by simp [third]
omit [Nontrivial R] in
@[simp] lemma half_map (x:R) : φ (half x)=half (φ x) := by simp [half]

omit [Nontrivial R] in
lemma v_map {Y T:R[X]} (ht:Centered T 12) :
    (vOf Y T).map φ.toRingHom=vOf (Y.map φ.toRingHom) (T.map φ.toRingHom) := by
  unfold vOf
  rw [map_divByMonic _ ht.monic,map_divByMonic _ ht.monic]
omit [Nontrivial R] in
lemma p_map {Y T:R[X]} (ht:Centered T 12) :
    (pOf Y T).map φ.toRingHom=pOf (Y.map φ.toRingHom) (T.map φ.toRingHom) := by
  unfold pOf
  rw [map_modByMonic _ ht.monic,map_divByMonic _ ht.monic]
lemma w_map {Y T:R[X]} (hy:Centered Y 32) (ht:Centered T 12) :
    (wOf Y T).map φ.toRingHom=wOf (Y.map φ.toRingHom) (T.map φ.toRingHom) := by
  unfold wOf
  rw [map_divByMonic _ (v_top hy ht).monic,v_map φ ht]
lemma l_map {Y T:R[X]} (hy:Centered Y 32) (ht:Centered T 12) :
    (lOf Y T).map φ.toRingHom=lOf (Y.map φ.toRingHom) (T.map φ.toRingHom) := by
  unfold lOf
  rw [map_modByMonic _ (v_top hy ht).monic,v_map φ ht]

lemma h_map {Y T:R[X]} (hy:Centered Y 32) (ht:Centered T 12) :
    φ (hOf Y T)=hOf (Y.map φ.toRingHom) (T.map φ.toRingHom) := by
  unfold hOf
  rw [←v_map φ ht,←w_map φ hy ht]
  simp [coeff_map,map_ofNat]

lemma fixL_map {Y T:R[X]} (hy:Centered Y 32) (ht:Centered T 12) (k:ℕ) (a:R) :
    (fixL Y T k a).map φ.toRingHom=fixL (Y.map φ.toRingHom) (T.map φ.toRingHom) k (φ a) := by
  unfold fixL
  rw [←l_map φ hy ht]
  simp [coeff_map]
omit [Nontrivial R] in
lemma fixP_map {Y T:R[X]} (ht:Centered T 12) (k:ℕ) (a:R) :
    (fixP Y T k a).map φ.toRingHom=fixP (Y.map φ.toRingHom) (T.map φ.toRingHom) k (φ a) := by
  unfold fixP
  rw [←p_map φ ht]
  simp [coeff_map]

omit [Nontrivial R] in
lemma T0_map (w:RowInput R) :
    (T0 w).map φ.toRingHom=T0 (mapInput φ w) := by simp [T0,mapInput]
lemma T1_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (T1 Y w).map φ.toRingHom=T1 (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold T1
  rw [fixL_map φ hy (T0_center w),T0_map]
  simp
lemma T2_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (T2 Y w).map φ.toRingHom=T2 (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold T2
  rw [fixL_map φ hy (T1_center Y w),T1_map φ hy];rfl
lemma T3_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (T3 Y w).map φ.toRingHom=T3 (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold T3
  rw [fixL_map φ hy (T2_center Y w),T2_map φ hy];rfl
lemma T4_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (T4 Y w).map φ.toRingHom=T4 (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold T4
  rw [fixP_map φ (T3_center Y w),map_mul,h_map φ hy (T3_center Y w),T3_map φ hy];rfl
lemma T5_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (T5 Y w).map φ.toRingHom=T5 (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold T5
  rw [fixP_map φ (T4_center Y w),T4_map φ hy];simp
lemma sectionT_map {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (sectionT Y w).map φ.toRingHom=sectionT (Y.map φ.toRingHom) (mapInput φ w) := by
  unfold sectionT
  rw [fixP_map φ (T5_center Y w),T5_map φ hy,map_mul,map_mul,h_map φ hy (T3_center Y w)]
  have hc := congrArg (fun p : S[X] => p.coeff 6) (v_map φ (Y:=Y) (T3_center Y w))
  rw [coeff_map] at hc
  change φ ((vOf Y (T3 Y w)).coeff 6) = _ at hc
  rw [hc,T3_map φ hy]
  rfl

#print axioms sectionT_map
end
end MultiplicationBudget.BRowBridge
