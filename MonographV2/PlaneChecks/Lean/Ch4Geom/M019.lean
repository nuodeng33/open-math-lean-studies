module
public import Ch4Geom.M010

-- Source DropUnion.ACCanonicalPrefix
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

def acCanonicalBasis (s:Rank32.Shape) (P:Mat33) : Fin 8→E32 := pivotReadBasis8 (shapePiv8 s) P
def acProjectorCenter (s:Rank32.Shape) (P : Mat33) : ℝ := -acCanonicalBasis s P 3 3 / 4

def acProjectorH (s:Rank32.Shape) (P : Mat33) : E32 := shiftVec32 (acProjectorCenter s P) (acCanonicalBasis s P 4)
def acProjectorT (s:Rank32.Shape) (P : Mat33) : E32 := shiftVec32 (acProjectorCenter s P) (acCanonicalBasis s P 5)

def acProjectorPrefixCoords (s:Rank32.Shape) (P : Mat33) : Fin 8→ℝ :=
  let H := acProjectorH s P
  let T := acProjectorT s P
  ![H 6,H 5,H 3,T 10,T 9,T 6-T 8*H 6,T 5-T 8*H 5,T 3-T 8*H 3]

theorem acCanonicalBasis_continuousAt (s:Rank32.Shape) {P : Mat33} (h : (pivotBlock8 (shapePiv8 s) P).det≠0) :
    ContinuousAt (acCanonicalBasis s) P := pivotReadBasis8_continuousAt _ h

theorem acProjectorCenter_continuousAt (s:Rank32.Shape) {P : Mat33} (h : (pivotBlock8 (shapePiv8 s) P).det≠0) :
    ContinuousAt (acProjectorCenter s) P := by
  have step : ∀ f : Mat33 → Fin 8 → E32, ContinuousAt f P →
      ContinuousAt (fun Q : Mat33 => -(f Q 3 3) / 4) P := by
    intro f hf
    have row : ContinuousAt (fun Q : Mat33 => f Q 3) P :=
      (continuous_apply (3 : Fin 8)).continuousAt.comp hf
    have slot : ContinuousAt (fun Q : Mat33 => f Q 3 3) P :=
      (continuous_apply (3 : Fin 33)).continuousAt.comp row
    exact slot.neg.div_const 4
  exact step (acCanonicalBasis s) (acCanonicalBasis_continuousAt s h)

lemma acCanonicalRow_continuousAt (s:Rank32.Shape) {P : Mat33} (h : (pivotBlock8 (shapePiv8 s) P).det≠0) (j : Fin 8) :
    ContinuousAt (fun Q : Mat33=>acCanonicalBasis s Q j) P := by
  have hA : Continuous (fun v : Fin 8→E32=>v j) := continuous_apply j
  exact hA.continuousAt.comp (acCanonicalBasis_continuousAt s h)

theorem acProjectorH_continuousAt (s:Rank32.Shape) {P : Mat33} (h : (pivotBlock8 (shapePiv8 s) P).det≠0) :
    ContinuousAt (acProjectorH s) P :=
  bShift_continuousAt (acProjectorCenter s) (fun Q=>acCanonicalBasis s Q 4) (acProjectorCenter_continuousAt s h) (acCanonicalRow_continuousAt s h 4)

theorem acProjectorT_continuousAt (s:Rank32.Shape) {P : Mat33} (h : (pivotBlock8 (shapePiv8 s) P).det≠0) :
    ContinuousAt (acProjectorT s) P :=
  bShift_continuousAt (acProjectorCenter s) (fun Q=>acCanonicalBasis s Q 5) (acProjectorCenter_continuousAt s h) (acCanonicalRow_continuousAt s h 5)

theorem acProjectorPrefixCoords_continuousAt (s:Rank32.Shape) {P : Mat33} (h : (pivotBlock8 (shapePiv8 s) P).det≠0) :
    ContinuousAt (acProjectorPrefixCoords s) P := by
  exact readHT_continuousAt (acProjectorH_continuousAt s h) (acProjectorT_continuousAt s h)

def acLowerDiff (s:Rank32.Shape) (P : Mat33) (u : Fin 25→ℝ) : Prop :=
  ∀ i : Fin 8,i.val<6 → nb u i-vecPoly32 (acCanonicalBasis s P i)∈normPrefixSpan .product20 u i.val

lemma acProjectorCenter_cross (s:Rank32.Shape) (P : Mat33) (u : Fin 25→ℝ) (hDiff : acLowerDiff s P u) : acProjectorCenter s P=bCenter u := by
  have h := bPrefix3_coeff3 u (hDiff 3 (by decide))
  rw [coeff_sub] at h
  have hh : (nb u 3).coeff 3=u 0 := by change (X^4+C (u 0)*X^3).coeff 3=u 0; simp [coeff_X_pow,coeff_C_mul]
  have hG := vecPoly32_coeff (acCanonicalBasis s P 3) (3:Fin 33)
  change (vecPoly32 (acCanonicalBasis s P 3)).coeff 3 = acCanonicalBasis s P 3 3 at hG
  rw [hh,hG] at h
  unfold acProjectorCenter bCenter
  linarith


lemma acProjectorH_cross_coeff (s:Rank32.Shape) (P : Mat33) (u : Fin 25→ℝ) (hDiff : acLowerDiff s P u) (k : Fin 33) (hk : k.val=3∨k.val=5∨k.val=6) :
    acProjectorH s P k=(H_drop (bCenteredPrefix u)).coeff k.val := by
  have h := bShiftCoeff_low4 u k.val (by rcases hk with h|h|h <;> simp [h]) (hDiff 4 (by decide))
  change ((nb u 4-vecPoly32 (acCanonicalBasis s P 4)).comp (X+C (bCenter u))).coeff k.val=0 at h
  rw [sub_comp,coeff_sub] at h
  unfold acProjectorH
  rw [acProjectorCenter_cross s P u hDiff]
  change ((vecPoly32 (acCanonicalBasis s P 4)).comp (X+C (bCenter u))).coeff k.val=(H_drop (bCenteredPrefix u)).coeff k.val
  rw [bCenter_octic] at h
  have he : (H_drop (bCenteredPrefix u)+C (bCenteredH4 u)*Q_poly+C (bCenteredH2 u)*S_poly+C (bCenteredH1 u)*X+C (bCenteredH0 u)).coeff k.val=(H_drop (bCenteredPrefix u)).coeff k.val := by
    rcases hk with h|h|h <;> simp [h,Q_poly,S_poly,coeff_X_pow,coeff_C_mul]
  rw [he] at h
  exact (sub_eq_zero.mp h).symm


lemma acProjectorT_cross_reduced (s:Rank32.Shape) (P : Mat33) (u : Fin 25→ℝ) (hDiff : acLowerDiff s P u) (k : Fin 33) (hk : k.val=3∨k.val=5∨k.val=6∨k.val=9∨k.val=10) :
    acProjectorT s P k-acProjectorT s P 8*(H_drop (bCenteredPrefix u)).coeff k.val=(T_drop (bCenteredPrefix u)).coeff k.val := by
  have h := bShiftReducedCoeff_low5 u k.val hk (hDiff 5 (by decide))
  let Q := (vecPoly32 (acCanonicalBasis s P 5)).comp (X+C (bCenter u))
  let R := (nb u 5).comp (X+C (bCenter u))
  change ((nb u 5-vecPoly32 (acCanonicalBasis s P 5)).comp (X+C (bCenter u))).coeff k.val-(H_drop (bCenteredPrefix u)).coeff k.val*((nb u 5-vecPoly32 (acCanonicalBasis s P 5)).comp (X+C (bCenter u))).coeff 8=0 at h
  rw [sub_comp,coeff_sub,coeff_sub] at h
  change R.coeff k.val-Q.coeff k.val-(H_drop (bCenteredPrefix u)).coeff k.val*(R.coeff 8-Q.coeff 8)=0 at h
  have he : R.coeff k.val-Q.coeff k.val-(H_drop (bCenteredPrefix u)).coeff k.val*(R.coeff 8-Q.coeff 8)= (T_drop (bCenteredPrefix u)).coeff k.val-Q.coeff k.val+(H_drop (bCenteredPrefix u)).coeff k.val*Q.coeff 8 := by
    dsimp [R]
    rw [bCenter_dodecic]
    rcases hk with h|h|h|h|h <;> simp [h,T_drop,H_drop,Q_poly,S_poly,coeff_X_pow,coeff_C_mul] <;> ring
  rw [he] at h
  unfold acProjectorT
  rw [acProjectorCenter_cross s P u hDiff]
  change Q.coeff k.val-Q.coeff 8*(H_drop (bCenteredPrefix u)).coeff k.val=(T_drop (bCenteredPrefix u)).coeff k.val
  linarith


private lemma readHT_exact (H T : E32) (p : PrefixParams)
    (hH : ∀ k : Fin 33, k.val=3 ∨ k.val=5 ∨ k.val=6 → H k = (H_drop p).coeff k.val)
    (hT : ∀ k : Fin 33, k.val=3 ∨ k.val=5 ∨ k.val=6 ∨ k.val=9 ∨ k.val=10 →
      T k - T 8 * (H_drop p).coeff k.val = (T_drop p).coeff k.val) :
    prefixCoords (readHT H T) = p := by
  have h6 := hH 6 (by decide)
  have h5 := hH 5 (by decide)
  have h3 := hH 3 (by decide)
  have t10 := hT 10 (by decide)
  have t9 := hT 9 (by decide)
  have t6 := hT 6 (by decide)
  have t5 := hT 5 (by decide)
  have t3 := hT 3 (by decide)
  cases p
  simp [H_drop,T_drop,coeff_X_pow,coeff_C_mul] at h6 h5 h3 t10 t9 t6 t5 t3
  change PrefixParams.mk (H 6) (H 5) (H 3) (T 10) (T 9) (T 6-T 8*H 6)
    (T 5-T 8*H 5) (T 3-T 8*H 3) = _
  rw [h6,h5,h3,t10,t9,t6,t5,t3]

theorem acProjectorPrefixCoords_cross (s:Rank32.Shape) (P : Mat33) (u : Fin 25→ℝ) (hDiff : acLowerDiff s P u) :
    prefixCoords (acProjectorPrefixCoords s P)=bCenteredPrefix u := by
  exact readHT_exact (acProjectorH s P) (acProjectorT s P) _
    (acProjectorH_cross_coeff s P u hDiff) (acProjectorT_cross_reduced s P u hDiff)

lemma acCanonical_cross_lower_diff (s:Rank32.Shape) (t : Rank32.Shape) (u : Fin 25→ℝ)
    (hd : (pivotBlock8 (shapePiv8 s) (normProj25 t u)).det≠0) :
    acLowerDiff s (normProj25 t u) u := by
  intro i hi
  have h := common_pivot_lower s t u i (by omega)
    (shapePiv_common6 s t i hi) hd
  rw [bNorm_common_prefix t u i.val (by omega),bNorm_common_vec t u i hi] at h
  exact common_pivot_poly u i h

theorem acCanonicalPrefix_actual (s:Rank32.Shape) (u:Fin 25→ℝ) :
    prefixCoords (acProjectorPrefixCoords s (normProj25 s u))=bCenteredPrefix u :=
  acProjectorPrefixCoords_cross s _ u (acCanonical_cross_lower_diff s s u (actual_norm_pivot_det s u))

#print axioms acCanonicalPrefix_actual
#print axioms acProjectorPrefixCoords_continuousAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
