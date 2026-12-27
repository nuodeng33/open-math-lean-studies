import SecondPoleLinkPeakDirectionSection

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 95000
set_option maxRecDepth 2500
set_option exponentiation.threshold 2048

variable {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ→R)

theorem read_d_factor (P Q : ArrayP) (a b d e : Expr) (i : ℕ) :
    (slot P i+a*slot Q i+coeffAt 2 i d+coeffAt 1 i e+coeffAt 0 i b).read x=
      (dFactor (poly x P) (poly x Q) (a.read x) (b.read x) (d.read x) (e.read x)).coeff i := by
  simp only [Expr.read_add,Expr.read_mul,slot_read,coeff_read,dFactor,
    coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,mul_ite,mul_one,mul_zero]

theorem read_c_factor (P Q : ArrayP) (a b : Expr) (i : ℕ) :
    (slot P i-(a*(coeffAt 4 i (num 1)+coeffAt 2 i (slot P 6-slot Q 2)+
      coeffAt 1 i (slot P 5-slot Q 1))+coeffAt 0 i b)).read x=
      (cFactor (poly x P) (poly x Q) (a.read x) (b.read x)).coeff i := by
  simp only [Expr.read_sub,Expr.read_add,Expr.read_mul,slot_read,coeff_read,num_read,
    map_one,cFactor,lowCorr,wbar,coeff_sub,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,
    coeff_X,mul_ite,mul_one,mul_zero]

theorem gateD_coeff (i : ℕ) :
    (gateD i).read x=(dFactor (poly x T) (poly x W) (data x).t (data x).c
      (data x).s (data x).r).coeff i := read_d_factor x T W t c s r i

theorem gateC_coeff (i : ℕ) :
    (gateC i).read x=(cFactor (poly x V) (poly x W) (data x).x (data x).u).coeff i :=
  read_c_factor x V W ξ u i

theorem corrector (p : Expr) (b : Fin 11 → Expr) (j k : Fin 11)
    (h : ∀ i,(b i).read x=0) : (b j-p*b k).read x=0 := by
  rw [Expr.read_sub,Expr.read_mul,h,h,mul_zero,sub_zero]

#print axioms read_d_factor
#print axioms read_c_factor
#print axioms corrector

theorem correct_all (w : Expr) (b : Fin 11 → Expr) (h : ∀ j,(b j).read x=0) (i : Fin 11) :
    ((![b 0,b 1,b 2,b 3-num (1/8)*w*b 1,b 4,b 5,b 6,
      b 7-num (1/4)*w*b 5,b 8,b 9,b 10-num (1/8)*w*b 8] : Fin 11→Expr) i).read x=0 := by
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact corrector x (num (1/8)*w) b 3 1 h
  · exact h 4
  · exact h 5
  · exact h 6
  · exact corrector x (num (1/4)*w) b 7 5 h
  · exact h 8
  · exact h 9
  · exact corrector x (num (1/8)*w) b 10 8 h

theorem corrected_system (h : ∀ j,(raw j).read x=0) (i : Fin 11) :
    (adjusted i).read x=0 := correct_all x w raw h i

#print axioms correct_all
#print axioms gateD_coeff
#print axioms gateC_coeff
#print axioms corrected_system
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional

