import SecondPoleLinkPeakDirectionGateForm

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 9000
set_option exponentiation.threshold 2048

variable {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ→R)

theorem interpreted_rows (u v : ℕ→Expr) (A B : R[X])
    (hu : ∀ j,(u j).read x=A.coeff j) (hv : ∀ j,(v j).read x=B.coeff j) (i : Fin 11) :
    ((![u 7,u 6,u 5,u 3,v 11,v 10,v 9,v 7,v 6,v 5,v 3] : Fin 11→Expr) i).read x=
      (![A.coeff 7,A.coeff 6,A.coeff 5,A.coeff 3,B.coeff 11,B.coeff 10,B.coeff 9,
        B.coeff 7,B.coeff 6,B.coeff 5,B.coeff 3] : Fin 11→R) i := by
  fin_cases i
  · exact hu 7
  · exact hu 6
  · exact hu 5
  · exact hu 3
  · exact hv 11
  · exact hv 10
  · exact hv 9
  · exact hv 7
  · exact hv 6
  · exact hv 5
  · exact hv 3

#print axioms interpreted_rows

variable [Nontrivial R] (hx : x 0^(1+1)=0)
include hx

theorem actualD : secD (poly x Y) (data x)=poly x D := by
  ext i
  by_cases hi : i<13
  · have e := Expr.eq_of_agrees x hx (List.all_eq_true.mp gate_D i (List.mem_range.mpr hi))
    rw [slot_read,gateD_coeff] at e
    rewrite [secD,secW,sec x hx,baseW x hx]
    exact e.symm
  have ht := secD_center (centered x (by decide) topY) (data x)
  rw [coeff_eq_zero_of_natDegree_lt (ht.degree.trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt ((centered x (by decide) topD).degree.trans_lt (by omega))]

theorem actualC : secC (poly x Y) (data x)=poly x C8 := by
  ext i
  by_cases hi : i<9
  · have e := Expr.eq_of_agrees x hx (List.all_eq_true.mp gate_C i (List.mem_range.mpr hi))
    rw [slot_read,gateC_coeff] at e
    rewrite [secC,secV,secW,sec x hx,baseV x hx,baseW x hx]
    exact e.symm
  have ht := secC_center (centered x (by decide) topY) (data x)
  rw [coeff_eq_zero_of_natDegree_lt (ht.degree.trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt ((centered x (by decide) topC8).degree.trans_lt (by omega))]

theorem readS (i : ℕ) : (S i).read x=(secS (poly x Y) (data x)).coeff i := by
  rewrite [secS,secQuot,actualD x hx,actualC x hx,(division x hx (by decide) topD boundedD boundedQ divD).1,
    (division x hx (by decide) topC8 boundedC8 boundedJ divC).2]
  exact value_diff x hx _ boundedC8 boundedJ i

theorem readR (i : ℕ) : (remD i).read x=(secR (poly x Y) (data x)).coeff i := by
  rewrite [secR,actualD x hx,(division x hx (by decide) topD boundedD boundedQ divD).2]
  exact value_diff x hx _ boundedD boundedQ i

theorem readProjected (i : ℕ) : (projected i).read x=(secRsub (poly x Y) (data x)).coeff i := by
  rw [secRsub,secBeta,actualC x hx,coeff_sub,coeff_C_mul,projected,Expr.read_sub,
    Expr.read_mul,readR x hx,readR x hx,slot_read]

theorem readRaw (i : Fin 11) : (raw i).read x=rows (NormalB.target (target x)) (data x) i := by
  rewrite [←original x hx]
  exact interpreted_rows x S projected (secS (poly x Y) (data x)) (secRsub (poly x Y) (data x))
    (readS x hx) (readProjected x hx) i

theorem readAdjusted (hz : rows (NormalB.target (target x)) (data x)=0) (i : Fin 11) :
    (adjusted i).read x=0 := by
  have h (j : Fin 11) : (raw j).read x=0 := (readRaw x hx j).trans (congrFun hz j)
  exact corrected_system x h i

#print axioms actualD
#print axioms actualC
#print axioms readS
#print axioms readR
#print axioms readProjected
#print axioms readRaw
#print axioms readAdjusted
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional


