import SecondPoleLinkPeakDirectionSection

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 9600000
set_option maxRecDepth 62000
set_option exponentiation.threshold 2048

variable {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ→R)

theorem coeff_poly (i j : ℕ) (v : Expr) :
    (coeffAt i j v).read x=((C (v.read x))*X^i).coeff j := by
  by_cases e : j=i
  · subst j
    simp [coeff_read,coeff_C_mul]
  simp [coeff_read,coeff_C_mul,e,Ne.symm e]

variable [Nontrivial R] (hx : x 0^(1+1)=0)
include hx

theorem actualD : secD (poly x Y) (data x)=poly x D := by
  ext i
  by_cases hi : i<13
  · have e := Expr.eq_of_agrees x hx (List.all_eq_true.mp gate_D i (List.mem_range.mpr hi))
    rw [secD,secW,sec x hx,baseW x hx,←slot_read x D,e]
    simp only [gateD,Expr.read_add,Expr.read_mul,coeff_poly,slot_read,pow_zero,pow_one,
      mul_one,dFactor,data,coeff_add,coeff_C_mul]
  rw [coeff_eq_zero_above (secD_center (centered x (by decide) topY) (data x)).degree.le (by omega),
    coeff_eq_zero_above (centered x (by decide) topD).degree.le (by omega)]

theorem actualC : secC (poly x Y) (data x)=poly x C8 := by
  ext i
  by_cases hi : i<9
  · have e := Expr.eq_of_agrees x hx (List.all_eq_true.mp gate_C i (List.mem_range.mpr hi))
    rw [secC,secV,secW,sec x hx,baseV x hx,baseW x hx,←slot_read x C8,e]
    simp only [gateC,Expr.read_sub,Expr.read_add,Expr.read_mul,coeff_poly,slot_read,
      num_read,map_one,pow_zero,pow_one,one_mul,mul_one,cFactor,lowCorr,wbar,data,
      coeff_add,coeff_sub,coeff_C_mul]
  rw [coeff_eq_zero_above (secC_center (centered x (by decide) topY) (data x)).degree.le (by omega),
    coeff_eq_zero_above (centered x (by decide) topC8).degree.le (by omega)]

theorem readS (i : ℕ) : (S i).read x=(secS (poly x Y) (data x)).coeff i := by
  rw [secS,secQuot,actualD x hx,actualC x hx,(division x hx (by decide) topD boundedD boundedQ divD).1,
    (division x hx (by decide) topC8 boundedC8 boundedJ divC).2]
  exact value_diff x hx _ boundedC8 boundedJ i

theorem readR (i : ℕ) : (remD i).read x=(secR (poly x Y) (data x)).coeff i := by
  rw [secR,actualD x hx,(division x hx (by decide) topD boundedD boundedQ divD).2]
  exact value_diff x hx _ boundedD boundedQ i

theorem readProjected (i : ℕ) : (projected i).read x=(secRsub (poly x Y) (data x)).coeff i := by
  rw [secRsub,secBeta,actualC x hx,coeff_sub,coeff_C_mul,projected,Expr.read_sub,
    Expr.read_mul,readR x hx,readR x hx,slot_read]

theorem readRaw (i : Fin 11) : (raw i).read x=rows (NormalB.target (target x)) (data x) i := by
  rw [←original x hx]
  fin_cases i
  · exact readS x hx 7
  · exact readS x hx 6
  · exact readS x hx 5
  · exact readS x hx 3
  · exact readProjected x hx 11
  · exact readProjected x hx 10
  · exact readProjected x hx 9
  · exact readProjected x hx 7
  · exact readProjected x hx 6
  · exact readProjected x hx 5
  · exact readProjected x hx 3

theorem readAdjusted (hz : rows (NormalB.target (target x)) (data x)=0) (i : Fin 11) :
    (adjusted i).read x=0 := by
  have h (j : Fin 11) : (raw j).read x=0 := (readRaw x hx j).trans (congrFun hz j)
  fin_cases i <;> simp [adjusted,h]

#print axioms coeff_poly
#print axioms actualD
#print axioms actualC
#print axioms readS
#print axioms readR
#print axioms readProjected
#print axioms readRaw
#print axioms readAdjusted
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
