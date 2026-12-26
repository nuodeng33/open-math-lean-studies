import SecondActualDualRows
import SecondPoleLinkBase
import SecondOriginalShiftError
import SecondOriginalHConstant
import SecondFiniteChart22Data
import SecondFinitePivotCertificate
import SecondFiniteLostProjection
import QuarterRankGeometry

/-! Integral coordinates for the unscaled labels of the original second
pencil. This step uses the actual familyTwo source and its absolute target. -/
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MultiplicationBudget.BRowBridge
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

theorem secondDual_unscaled :
    secondOriginalDualSource = SecondPole.packed src₁ secondOriginalRawLabels := by
  funext j
  change twoSlots (C (secondOriginalRawLabels j)*X^(src₁ j%2)) = _
  by_cases h : src₁ j%2=0
  · rw [show SecondPole.packed src₁ secondOriginalRawLabels j =
      (⟨secondOriginalRawLabels j,0⟩:DualNumber PencilSource) from ite_eq_left h,h,pow_zero,mul_one]
    apply TrivSqZeroExt.ext
    · exact coeff_C_zero
    change (C (secondOriginalRawLabels j)).coeff 1 = 0
    rw [coeff_C,ite_eq_right (by decide)]
  rw [show SecondPole.packed src₁ secondOriginalRawLabels j =
      (⟨0,secondOriginalRawLabels j⟩:DualNumber PencilSource) from ite_eq_right h,
    show src₁ j%2=1 by omega,pow_one]
  apply TrivSqZeroExt.ext
  · change (C (secondOriginalRawLabels j)*X).coeff 0 = 0
    rw [coeff_C_mul,coeff_X,ite_eq_right (by decide),mul_zero]
  change (C (secondOriginalRawLabels j)*X).coeff 1 = secondOriginalRawLabels j
  rw [coeff_C_mul,coeff_X,ite_eq_left rfl,mul_one]

variable {R Γ : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
  [LinearOrderedCommGroupWithZero Γ] (V : Valuation PencilSource Γ) (i : R →+* PencilSource)
  (hi : ∀ a, SecondPole.scalarLift i a ↔ V a ≤ 1)
  (hy : ∀ j, V (secondOriginalTargetLabels j) ≤ 1)

include hi hy in
theorem second_raw_eleven :
    (∀ j, SecondPole.scalarLift i (secondOriginalRawLabels j)) ↔
      SecondPole.allBounds V secondOriginalDualRow := by
  let _ : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R
  have hF : AffineB.F (SecondPole.packed src₁ secondOriginalRawLabels) =
      NormalB.target (SecondPole.packed dst₁ secondOriginalTargetLabels) := by
    rw [←secondDual_unscaled]
    exact secondOriginalDual_target_eq
  rw [secondOriginalDualRow,secondDual_unscaled]
  exact SecondPole.bounded_raw_iff V i hi src₁ dst₁ secondOriginalRawLabels secondOriginalTargetLabels hy hF

include hi hy in
theorem second_raw_first_bounds (h : SecondPole.firstBounds V secondOriginalDualRow) :
    ∀ j, src₁ j % 2 = 0 → V (secondOriginalRawLabels j) ≤ 1 := by
  have hr := secondOriginalDual_recover
  rw [secondDual_unscaled] at hr
  exact SecondPole.first_bounds_recover V i hi src₁ dst₁ secondOriginalRawLabels
    secondOriginalTargetLabels hy secondOriginalDualRow hr h

#print axioms secondDual_unscaled
#print axioms second_raw_eleven
#print axioms second_raw_first_bounds

end
end MultiplicationBudget.BReflection.Semilinear

/-! The displacement by tW drops out of all selected high slots of the
undisplaced base remainder. This identity holds over the dual algebra and does
not require t to have valuation at most one. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000

variable {R : Type} [CommRing R] [Nontrivial R]

theorem quartic_error {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12) (t : R) :
    let W := wOf Y T
    let E := C t*W
    let J := Y/ₘ(T+E)-Y/ₘT+E*vOf Y T
    J.natDegree ≤ 4 ∧ J.coeff 3 = -(t*(pOf Y T).coeff 11) := by
  let V := vOf Y T
  let W := wOf Y T
  let E := C t*W
  let D := T+E
  let P := pOf Y T
  let J := Y/ₘD-Y/ₘT+E*V
  let Z := Y%ₘT-E*P+E*E*V
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have he : E.natDegree ≤ 4 := (natDegree_C_mul_le ..).trans hw.degree.le
  have hd : Centered D 12 := ht.add (q:=E) (by omega)
  have hJ : J.natDegree ≤ 4 :=
    twelfth_displacement_bound (b:=4) hy ht he le_rfl (by decide) (by decide)
  have hq : J = Z /ₘ D := twelfth_displacement Y T E hd
  have h1 : (D*J).coeff 15 = J.coeff 3 := by
    have h := coeff_mul_next_bound hd.degree.le hJ (by decide) (by decide)
    rw [hd.top,hd.prev (by decide),one_mul,zero_mul,add_zero] at h
    exact h
  have h2 : (E*P).coeff 15 = t*P.coeff 11 := by
    have hp : P.natDegree ≤ 11 := Nat.le_of_lt_succ (p_bound ht)
    have h := high_coeff_mul he hp
    have hE : E.coeff 4=t := by rw [show E=C t*W from rfl,coeff_C_mul,hw.top,mul_one]
    rw [hE] at h
    exact h
  have h3 : (E*E*V).coeff 15 = 0 := by
    have h : (W*W*V).coeff 15=0 := ((hw.mul hw).mul hv).prev (by decide)
    have heq : E*E*V = C t*(C t*(W*W*V)) := by unfold E;ring
    rw [heq,coeff_C_mul,coeff_C_mul,h,mul_zero,mul_zero]
  have h4 : (Y%ₘT).coeff 15=0 :=
    coeff_eq_zero_of_natDegree_lt ((rem_bound (p:=Y) ht.monic ht.degree (by decide : 0<12)).trans (by decide))
  have h5 : (Z%ₘD).coeff 15=0 :=
    coeff_eq_zero_of_natDegree_lt ((rem_bound (p:=Z) hd.monic hd.degree (by decide : 0<12)).trans (by decide))
  have hh := modByMonic_add_div Z D
  rw [←hq] at hh
  have hc := congrArg (fun p : R[X] => p.coeff 15) hh
  change (Z%ₘD+D*J).coeff 15=Z.coeff 15 at hc
  rw [coeff_add,h5,h1,zero_add] at hc
  refine ⟨hJ,?_⟩
  change J.coeff 3 = -(t*P.coeff 11)
  rw [hc,show Z=Y%ₘT-E*P+E*E*V from rfl,coeff_add,coeff_sub,h2,h3,h4,zero_sub,add_zero]

variable [Algebra ℚ R]

/-- Subtract the displaced quartic from the division error. Both terms
have the same third coefficient. The remaining correction is invisible to
slots 7,6,5,3. This uses the original defining equation for the slot 11. -/
theorem erase_t {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (j : ℕ) (hj : 4<j ∨ j=3) :
    (secS Y {w with c:=0,s:=0,r:=0,u:=0}).coeff j =
      (secS Y {w with t:=0,c:=0,s:=0,r:=0,u:=0}).coeff j := by
  let z : RowInput R := {w with c:=0,s:=0,r:=0,u:=0}
  let z₀ : RowInput R := {w with t:=0,c:=0,s:=0,r:=0,u:=0}
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let E := C w.t*W
  let U := secC Y z
  let L := W*wbar V W-U
  let J := Y/ₘ(T+E)-Y/ₘT+E*V
  let Z := J-C (w.t*w.x)*L
  have ht : Centered T 12 := section_center Y w
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have hu : Centered U 8 := secC_center hy z
  have h₁ : U=V-C w.x*wbar V W := by
    change V-(C w.x*wbar V W+C 0)=_
    rw [map_zero,add_zero]
  have h₂ : L=C w.x*wbar V W-(V-W*wbar V W) := by
    unfold L
    rw [h₁]
    ring
  have hl : L.natDegree≤4 := by
    rw [h₂]
    exact bound_sub_same ((natDegree_C_mul_le ..).trans (wbar_bound V W)) (wbar_mul_slots hv hw).1
  have h3 : L.coeff 3 = -hOf Y T := by
    have hh : (wbar V W).coeff 3=0 := (wbar_top V W).prev (by decide)
    rw [h₂,coeff_sub,coeff_C_mul,hh,mul_zero,zero_sub,(wbar_mul_slots hv hw).2]
    rfl
  have hJ : J.natDegree≤4 ∧ J.coeff 3 = -(w.t*(pOf Y T).coeff 11) := quartic_error hy ht w.t
  have hZ : Z.natDegree ≤ 4 :=
    bound_sub_same hJ.1 ((natDegree_C_mul_le ..).trans hl)
  have h11 : (pOf Y T).coeff 11=w.x*hOf Y T := (sectionT_ok hy w).P11
  have hZj : Z.coeff j=0 := by
    rcases hj with h|rfl
    · exact coeff_eq_zero_above hZ h
    unfold Z
    rw [coeff_sub,coeff_C_mul,hJ.2,h3,h11]
    ring
  have hQ : Y/ₘ(T+E)=Y/ₘT-U*(E+C (w.t*w.x))+Z := by
    unfold Z J L
    rw [h₁]
    unfold E
    rw [map_mul]
    ring
  have hs : (U*(E+C (w.t*w.x)))%ₘU=0 :=
    (modByMonic_eq_zero_iff_dvd hu.monic).mpr (dvd_mul_right _ _)
  have hm : Z%ₘU=Z := (modByMonic_eq_self_iff hu.monic).mpr
    (degree_lt_of_bound hZ hu.monic hu.degree (by decide))
  have hz : secD Y z=T+E := by
    change T+C w.t*W+C 0*X^2+C 0*X+C 0=T+C w.t*W
    simp
  have hz₀ : secD Y z₀=T := by
    change T+C 0*W+C 0*X^2+C 0*X+C 0=T
    simp
  change ((Y/ₘsecD Y z)%ₘU).coeff j=((Y/ₘsecD Y z₀)%ₘU).coeff j
  rw [hz,hz₀,hQ,add_modByMonic,sub_modByMonic,hs,sub_zero,hm,coeff_add,hZj,add_zero]

#print axioms quartic_error
#print axioms erase_t
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! The unretained chart, using the literal two high readouts. If the two
leading shifted slots survive, the two next slots cannot both have zero
product while both high readouts vanish. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.QuarterRank Set
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {E : Type} [Field E] [Algebra ℚ E]

theorem read_469 (x : ℕ → E) :
    evalR 41 x chart22Val469 = algebraMap ℚ E (2/3)*x 2*x 3+
      x 0*x 1*(-16*x 13^2-2*x 17+90*x 13*x 24-120*x 24^2) := by
  have h : chart22Val469 = mergeRat
      (scaleRat (2/3) (mulRat (secondChartVar 2) (secondChartVar 3)))
      (mulRat (mulRat (secondChartVar 0) (secondChartVar 1))
        (mergeRat (scaleRat (-16) (mulRat (secondChartVar 13) (secondChartVar 13)))
          (mergeRat (scaleRat (-2) (secondChartVar 17))
            (mergeRat (scaleRat 90 (mulRat (secondChartVar 13) (secondChartVar 24)))
              (scaleRat (-120) (mulRat (secondChartVar 24) (secondChartVar 24))))))) := by decide +kernel
  rw [h]
  repeat' first | rw [evalR_merge] | rw [evalR_scale] | rw [evalR_mul 41 x (d1:=10) (d2:=10) (by decide) _ _ (by decide +kernel) (by decide +kernel)]
  repeat' first | rw [secondChartVar_eval 41 0 (by decide)] | rw [secondChartVar_eval 41 1 (by decide)] | rw [secondChartVar_eval 41 2 (by decide)] | rw [secondChartVar_eval 41 3 (by decide)] | rw [secondChartVar_eval 41 13 (by decide)] | rw [secondChartVar_eval 41 17 (by decide)] | rw [secondChartVar_eval 41 24 (by decide)]
  simp only [map_neg,map_ofNat]
  ring

theorem read_470 (x : ℕ → E) :
    evalR 41 x chart22Val470 = x 0*x 1*(45*x 13-120*x 24) := by
  have h : chart22Val470 = mulRat (mulRat (secondChartVar 0) (secondChartVar 1))
      (mergeRat (scaleRat 45 (secondChartVar 13))
        (scaleRat (-120) (secondChartVar 24))) := by decide +kernel
  rw [h]
  repeat' first | rw [evalR_merge] | rw [evalR_scale] | rw [evalR_mul 41 x (d1:=10) (d2:=10) (by decide) _ _ (by decide +kernel) (by decide +kernel)]
  repeat' first | rw [secondChartVar_eval 41 0 (by decide)] | rw [secondChartVar_eval 41 1 (by decide)] | rw [secondChartVar_eval 41 13 (by decide)] | rw [secondChartVar_eval 41 24 (by decide)]
  simp only [map_neg,map_ofNat]
  ring

theorem neither_high {L : Fin 31 → E} (hi : AlgebraicIndependent ℚ L)
    (x : ℕ → E) (h13 : x 13=L 28) (h17 : x 17=L 24)
    (h0 : evalR 41 x chart22Val469=0) (h1 : evalR 41 x chart22Val470=0)
    (hab : x 0*x 1 ≠ 0) : x 2*x 3 ≠ 0 := by
  let _ : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  intro h
  rw [read_470,h13] at h1
  rw [read_469,h13,h17,mul_assoc (algebraMap ℚ E (2/3)),h,mul_zero,zero_add] at h0
  have hd : x 24=3*L 28/8 := by
    linear_combination -(1/120:E)*((mul_eq_zero.mp h1).resolve_left hab)
  have hp := (mul_eq_zero.mp h0).resolve_left hab
  rw [hd] at hp
  have he : L 24 = 7*L 28^2/16 := by linear_combination -hp/2
  let p : Fin 1 → E := ![L 28]
  let ι : Fin 2 → Fin 31 := ![28,24]
  let K := IntermediateField.adjoin ℚ (range p)
  have hm : L 28 ∈ K := IntermediateField.subset_adjoin _ _ ⟨0,rfl⟩
  have hk : L 24 ∈ K := by
    rw [he]
    exact K.div_mem (K.mul_mem (K.natCast_mem 7) (pow_mem hm 2)) (K.natCast_mem 16)
  have hj : Function.Injective ι := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact ((by decide : (28:Fin 31) ≠ 24) hij).elim
    · exact ((by decide : (24:Fin 31) ≠ 28) hij).elim
    rfl
  have hK (i : Fin 2) : (L ∘ ι) i ∈ K := by
    fin_cases i
    · exact hm
    exact hk
  have bad := (readout_rank (hi.comp ι hj) hK).trans (rank_range_le p)
  exact (by decide : ¬(2:ℕ∞) ≤ 1) bad

#print axioms read_469
#print axioms read_470
#print axioms neither_high
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! Hold the unshifted target and the three highest chosen coefficients
fixed. Vary f,g by changing the section T. The two zero-section high
readouts change by 2fg/3 and zero, respectively. -/

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000

variable {R : Type} [CommRing R] [Nontrivial R]

theorem sextic_error {Y T E : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (he : E.natDegree ≤ 6) :
    let J := Y/ₘ(T+E)-Y/ₘT+E*vOf Y T
    J.natDegree ≤ 8 ∧ J.coeff 7 = 2*E.coeff 6*E.coeff 5 := by
  let D := T+E
  let V := vOf Y T
  let P := pOf Y T
  let J := Y/ₘD-Y/ₘT+E*V
  let Z := Y%ₘT-E*P+E*E*V
  have hv : Centered V 8 := v_top hy ht
  have hd : Centered D 12 := ht.add (q:=E) (by omega)
  have hq : J = Z /ₘ D := twelfth_displacement Y T E hd
  have hr : (Y%ₘT).natDegree < 12 := rem_bound ht.monic ht.degree (by decide)
  have hp : P.natDegree < 12 := p_bound ht
  have h₁ : (E*P).natDegree ≤ 17 := natDegree_mul_le.trans (by omega)
  have h₂ : (E*E).natDegree ≤ 12 := natDegree_mul_le.trans (by omega)
  have h₃ : (E*E*V).natDegree ≤ 20 := natDegree_mul_le.trans (by rw [hv.degree];omega)
  have hz : Z.natDegree ≤ 20 := bound_add_same (bound_sub_same (by omega) (by omega)) h₃
  have hJ : J.natDegree ≤ 8 := by
    rw [hq,natDegree_divByMonic _ hd.monic,hd.degree]
    omega
  have hee : (E*E).coeff 11=2*E.coeff 6*E.coeff 5 := by
    have h := coeff_mul_next_bound he he (by decide) (by decide)
    change (E*E).coeff 11=E.coeff 6*E.coeff 5+E.coeff 5*E.coeff 6 at h
    rw [h]
    ring
  have hprod : (E*E*V).coeff 19=2*E.coeff 6*E.coeff 5 := by
    have h := coeff_mul_next_bound h₂ hv.degree.le (by decide) (by decide)
    rw [hv.prev (by decide),hv.top,mul_zero,zero_add,mul_one] at h
    exact h.trans hee
  have hzt : Z.coeff 19 = 2*E.coeff 6*E.coeff 5 := by
    unfold Z
    rw [coeff_add,coeff_sub,coeff_eq_zero_of_natDegree_lt (hr.trans (by decide : 12<19)),
      coeff_eq_zero_above h₁ (by decide : 17<19),hprod,sub_zero,zero_add]
  have hdj : (D*J).coeff 19 = J.coeff 7 := by
    have h := coeff_mul_next_bound hd.degree.le hJ (by decide) (by decide)
    rw [hd.top,hd.prev (by decide),one_mul,zero_mul,add_zero] at h
    exact h
  have hh := modByMonic_add_div Z D
  rw [←hq] at hh
  have hc := congrArg (fun p : R[X] => p.coeff 19) hh
  change (Z%ₘD+D*J).coeff 19=Z.coeff 19 at hc
  have hrem : (Z%ₘD).natDegree<12 := rem_bound hd.monic hd.degree (by decide)
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (hrem.trans (by decide : 12<19)),hdj,zero_add,hzt] at hc
  exact ⟨hJ,hc⟩

/-- P has the same three top slots on both sides. Hence the displacement
2E + W(V'−V) is constant. The crucial degree-eight bound includes the
quotient error and the term (L+E)(V'−V). -/
theorem sextic_constant {Y T E : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (he : E.natDegree ≤ 6) (hl : (lOf Y T).coeff 7=0)
    (hp : (pOf Y (T+E)-pOf Y T).natDegree ≤ 8) :
    let U := vOf Y (T+E)-vOf Y T
    let Q := 2*E + wOf Y T*U
    let J := Y/ₘ(T+E)-Y/ₘT+E*vOf Y T
    Q.natDegree ≤ 0 ∧ pOf Y (T+E)-pOf Y T =
      J-(lOf Y T+E)*U-vOf Y T*Q := by
  let D := T+E
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let J := Y/ₘD-Y/ₘT+E*V
  let U := vOf Y D-V
  let Q := 2*E+W*U
  let P := pOf Y D-pOf Y T
  have hv : Centered V 8 := v_top hy ht
  have hu : U.natDegree ≤ 2 := v_diff_bound hy ht he (by decide)
  have hJ : J.natDegree ≤ 8 := (sextic_error hy ht he).1
  have hL : L.natDegree ≤ 6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ht)) hl (by decide)
  have h₁ : ((L+E)*U).natDegree ≤ 8 :=
    natDegree_mul_le.trans (Nat.add_le_add (bound_add_same hL he) hu)
  have h₀ : L+V*W=T := modByMonic_add_div _ _
  have hT : pOf Y T+T*V=Y/ₘT := modByMonic_add_div _ _
  have hD : pOf Y D+D*vOf Y D=Y/ₘD := modByMonic_add_div _ _
  have heq : P=J-(L+E)*U-V*Q := by
    unfold P J Q U
    rw [←hT,←hD]
    unfold D
    linear_combination (vOf Y (T+E)-V)*h₀
  refine ⟨?_,heq⟩
  have hh : V*Q=J-(L+E)*U-P := by rw [heq];ring
  have hdeg : (V*Q).natDegree ≤ 8 := by
    rw [hh]
    exact bound_sub_same (bound_sub_same hJ h₁) hp
  change Q.natDegree ≤ 0
  by_cases hq : Q=0
  · rw [hq,natDegree_zero]
  by_contra! hh'
  have hh0 := high_coeff_mul hv.degree.le (show Q.natDegree ≤ Q.natDegree from le_rfl)
  rw [hv.top,one_mul,coeff_eq_zero_above hdeg (by omega : 8 < 8+Q.natDegree)] at hh0
  exact (leadingCoeff_ne_zero.mpr hq) hh0.symm

variable [Algebra ℚ R]

theorem sextic_slots {Y T E : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (he : E.natDegree ≤ 6) (hl : (lOf Y T).coeff 7=0)
    (hp : (pOf Y (T+E)-pOf Y T).natDegree ≤ 8) :
    let L := lOf Y T
    let L' := lOf Y (T+E)
    let W := wOf Y T
    3*((pOf Y (T+E)).coeff 7-(pOf Y T).coeff 7) =
      2*(L'.coeff 6*L'.coeff 5-L.coeff 6*L.coeff 5) ∧
    L'.coeff 3-L.coeff 3=
      W.coeff 2*(L'.coeff 5-L.coeff 5)+W.coeff 1*(L'.coeff 6-L.coeff 6) := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let L' := lOf Y (T+E)
  let J := Y/ₘ(T+E)-Y/ₘT+E*V
  let U := vOf Y (T+E)-V
  let Q := 2*E+W*U
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have hu : U.natDegree ≤ 2 := v_diff_bound hy ht he (by decide)
  have hL : L.natDegree ≤ 6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ht)) hl (by decide)
  obtain ⟨hQ,hP⟩ := sextic_constant hy ht he hl hp
  change Q.natDegree ≤ 0 at hQ
  change pOf Y (T+E)-pOf Y T=J-(L+E)*U-V*Q at hP
  have heq : L'-L = E-W*U := l_diff_formula hy ht he (by decide)
  have hq (j : ℕ) (hj : 0<j) : 2*E.coeff j+(W*U).coeff j=0 := by
    have h : (2*E+W*U).coeff j=0 := coeff_eq_zero_above hQ hj
    rw [coeff_add,two_mul,coeff_add,←two_mul] at h
    exact h
  have hU₂ : U.coeff 2 = -(2*E.coeff 6) := by
    have h : (W*U).coeff 6=W.coeff 4*U.coeff 2 := high_coeff_mul hw.degree.le hu
    rw [hw.top,one_mul] at h
    linear_combination hq 6 (by decide)-h
  have hU₁ : U.coeff 1 = -(2*E.coeff 5) := by
    have h := coeff_mul_next_bound hw.degree.le hu (by decide) (by decide)
    rw [hw.top,hw.prev (by decide),one_mul,zero_mul,add_zero] at h
    change (W*U).coeff 5=U.coeff 1 at h
    linear_combination hq 5 (by decide)-h
  have hslot (j : ℕ) (hj : 0<j) : L'.coeff j=L.coeff j+3*E.coeff j := by
    have h := congrArg (fun p : R[X] => p.coeff j) heq
    change (L'-L).coeff j=(E-W*U).coeff j at h
    rw [coeff_sub,coeff_sub] at h
    linear_combination h-hq j hj
  constructor
  · have hC : Q=C (Q.coeff 0) := by
      ext j
      cases j with
      | zero => rw [coeff_C_zero]
      | succ j =>
        rw [coeff_eq_zero_above hQ (Nat.succ_pos j),coeff_C,ite_eq_right (by omega)]
    have hVQ : (V*Q).coeff 7=0 := by
      rw [hC,mul_comm,coeff_C_mul,hv.prev (by decide),mul_zero]
    have hJ : J.coeff 7 = 2*E.coeff 6*E.coeff 5 := (sextic_error hy ht he).2
    have hLU : ((L+E)*U).coeff 7=(L+E).coeff 6*U.coeff 1+(L+E).coeff 5*U.coeff 2 :=
      coeff_mul_next_bound (bound_add_same hL he) hu (by decide) (by decide)
    have h := congrArg (fun p : R[X] => p.coeff 7) hP
    change (pOf Y (T+E)-pOf Y T).coeff 7=(J-(L+E)*U-V*Q).coeff 7 at h
    rw [coeff_sub,coeff_sub,coeff_sub,hVQ,hLU,hJ,hU₁,hU₂,coeff_add,coeff_add] at h
    change 3*((pOf Y (T+E)).coeff 7-(pOf Y T).coeff 7) =
      2*(L'.coeff 6*L'.coeff 5-L.coeff 6*L.coeff 5)
    rw [hslot 6 (by decide),hslot 5 (by decide)]
    linear_combination 3*h
  have hW : (W*U).coeff 3 = W.coeff 1*U.coeff 2+W.coeff 2*U.coeff 1 := by
    have h3 : U.coeff 3=0 := coeff_eq_zero_above hu (by decide)
    have hw3 : W.coeff 3=0 := hw.prev (by decide)
    rw [coeff_mul,show Finset.antidiagonal 3={(0,3),(1,2),(2,1),(3,0)} by decide +kernel]
    norm_num [Finset.sum_insert,h3,hw3]
  rw [hU₂,hU₁] at hW
  change L'.coeff 3-L.coeff 3=
    W.coeff 2*(L'.coeff 5-L.coeff 5)+W.coeff 1*(L'.coeff 6-L.coeff 6)
  rw [hslot 3 (by decide),hslot 5 (by decide),hslot 6 (by decide)]
  apply sub_eq_zero.mp
  apply two_mul_eq_zero
  linear_combination 3*(hq 3 (by decide)-hW)

/-- Erase both f and g at x=0. This holds over dual numbers, before
normalization or reduction at a prime. -/
theorem erase_fg {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    let T := sectionT Y {w with x:=0,f:=0,g:=0}
    let D := sectionT Y {w with x:=0}
    let W := wOf Y D
    3*(pOf Y D).coeff 7 = 3*(pOf Y T).coeff 7+2*w.f*w.g ∧
    (lOf Y D).coeff 3-W.coeff 2*w.g-W.coeff 1*w.f=(lOf Y T).coeff 3 := by
  let u : RowInput R := {w with x:=0,f:=0,g:=0}
  let z : RowInput R := {w with x:=0}
  let T := sectionT Y u
  let D := sectionT Y z
  let E := D-T
  have h : SectionOK Y u T := sectionT_ok hy _
  have d : SectionOK Y z D := sectionT_ok hy _
  have he : T+E=D := by unfold E;ring
  have he7 : E.natDegree ≤ 7 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    unfold E
    rw [coeff_sub]
    by_cases h8 : j=8
    · rw [h8,d.d,h.d];exact sub_self _
    by_cases h9 : j=9
    · rw [h9,d.b,h.b];exact sub_self _
    by_cases h10 : j=10
    · rw [h10,d.a,h.a];exact sub_self _
    by_cases h11 : j=11
    · subst j;rw [d.cent.prev (by decide),h.cent.prev (by decide),sub_self]
    by_cases h12 : j=12
    · rw [h12,d.cent.top,h.cent.top,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [d.cent.degree];omega),
      coeff_eq_zero_of_natDegree_lt (by rw [h.cent.degree];omega),sub_self]
  have he6 : E.natDegree ≤ 6 := by
    have heq := l_diff_coeff hy h.cent he7 (by decide) le_rfl
    rw [he,d.L7,h.L7,zero_add] at heq
    exact degree_drop_of_coeff he7 (three_mul_eq_zero heq.symm) (by decide)
  have hp : (pOf Y (T+E)-pOf Y T).natDegree ≤ 8 := by
    rw [he,natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_sub]
    by_cases h9 : j=9
    · rw [h9,d.P9,h.P9,show z.x=0 from rfl,
        mul_zero,mul_zero,zero_mul,zero_mul,sub_self]
    by_cases h10 : j=10
    · rw [h10,d.P10,h.P10,sub_self]
    by_cases h11 : j=11
    · rw [h11,d.P11,h.P11,show z.x=0 from rfl,
        zero_mul,zero_mul,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt ((p_bound (Y:=Y) d.cent).trans_le (by omega : 12 ≤ j)),
      coeff_eq_zero_of_natDegree_lt ((p_bound (Y:=Y) h.cent).trans_le (by omega : 12 ≤ j)),sub_self]
  have hw := w_diff_eq hy h.cent he6 (by decide)
  rw [he] at hw
  obtain ⟨h₀,h₁⟩ := sextic_slots hy h.cent he6 h.L7 hp
  rw [he,d.L6,d.L5,h.L6,h.L5] at h₀ h₁
  change 3*((pOf Y D).coeff 7-(pOf Y T).coeff 7)=2*(w.f*w.g-0*0) at h₀
  change (lOf Y D).coeff 3-(lOf Y T).coeff 3=
    (wOf Y T).coeff 2*(w.g-0)+(wOf Y T).coeff 1*(w.f-0) at h₁
  refine ⟨?_,?_⟩
  · change 3*(pOf Y D).coeff 7 = 3*(pOf Y T).coeff 7+2*w.f*w.g
    linear_combination h₀
  change (lOf Y D).coeff 3-(wOf Y D).coeff 2*w.g-(wOf Y D).coeff 1*w.f=(lOf Y T).coeff 3
  rw [hw]
  linear_combination h₁

#print axioms sextic_error
#print axioms sextic_constant
#print axioms sextic_slots
#print axioms erase_fg
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
