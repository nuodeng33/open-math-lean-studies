import FirstPeakOcticJetSamples
import SecondOriginalConstantShift
import FirstPeakOcticJetReciprocalEstimates

/-! With a pole in the independent constant c, the first four rows are unchanged and every lower row is affine in c. The coefficient is recovered from two original bounded samples. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace PoleC
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {y : K[X]} {w : RowInput K}
def shift (w : RowInput K) (i : K) := {w with c:=i}

theorem low (hy : Centered y 32) (w : RowInput K) (j : ℕ) (hj : 4<j ∨ j=3) :
    (secRsub y w).coeff j = (secRsub y (shift w 0)).coeff j+
      w.c*((secRsub y (shift w 1)).coeff j-(secRsub y (shift w 0)).coeff j) := by
  have p := actual_original_low_c_affine hy w j hj
  have q := actual_original_low_c_affine hy (shift w 1) j hj
  have e :
      (secRsub y (shift w 1)).coeff j=(secRsub y (shift w 0)).coeff j -
       1*((pOf y (secD y (shift w 0))).coeff j-
         (pOf y (secD y (shift w 0))).coeff 8*(secC y (shift w 0)).coeff j) := q
  rw [p,e]
  change (secRsub y (shift w 0)).coeff j-w.c*
    ((pOf y (secD y (shift w 0))).coeff j-
     (pOf y (secD y (shift w 0))).coeff 8*(secC y (shift w 0)).coeff j)=_
  ring

theorem scalar (hy : Centered y 32) (w : RowInput K) (i : Fin 11) (hi : 4≤ i.val) :
    rows y w i=rows y (shift w 0) i+w.c*(rows y (shift w 1) i-rows y (shift w 0) i) := by
  fin_cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact low hy w 11 (by decide)
  · exact low hy w 10 (by decide)
  · exact low hy w 9 (by decide)
  · exact low hy w 7 (by decide)
  · exact low hy w 6 (by decide)
  · exact low hy w 5 (by decide)
  · exact low hy w 3 (by decide)

theorem quotient (hy : Centered y 32) (w : RowInput K) (j : ℕ)
    (hj : j=7 ∨ j=6 ∨ j=5 ∨ j=3) :
    (secS y w).coeff j=(secS y (shift w 0)).coeff j := by
  rcases hj with rfl|h
  · rw [high_eq_seven hy w,high_eq_seven hy (shift w 0)];rfl
  rw [cubic_shift hy w _ h,cubic_shift hy (shift w 0) _ h]
  rfl

theorem high (m : Model v y w) (i : Fin 11) (hi : i.val<4) :
    rows y (shift w 0) i=0 := by
  have z : rows y w i=0 := congrFun m.solve i
  rw [←z]
  fin_cases i
  · exact (quotient m.center w 7 (by decide)).symm
  · exact (quotient m.center w 6 (by decide)).symm
  · exact (quotient m.center w 5 (by decide)).symm
  · exact (quotient m.center w 3 (by decide)).symm
  all_goals exact absurd hi (by decide)

theorem equalities (m : Model v y w) (p : w.c≠0) (i : Fin 11) (hi : 4≤ i.val) :
    rows y (shift w 1) i+(w.c⁻¹-1)*rows y (shift w 0) i=0 := by
  apply mul_left_cancel₀ p
  rw [mul_add,←mul_assoc w.c (w.c⁻¹-1),mul_sub,mul_inv_cancel₀ p,mul_zero]
  have t : rows y w i=0 := congrFun m.solve i
  linear_combination t-scalar m.center w i hi

#print axioms low
#print axioms scalar
#print axioms quotient
#print axioms high
#print axioms equalities
end PoleC
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Both constants have exact affine responses on their respective rows. The low rows are read with the quotient constant set to zero even at a pole. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace PoleC
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open InverseX (row)
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {y : K[X]} {w : RowInput K}

theorem independent (y : K[X]) (w : RowInput K) (d : K) (i : Fin 11)
    (h : 4≤ i.val) : rows y (atU w d) i=rows y w i := by
  have same (j : ℕ) (hj : 4<j ∨ j=3) :
      (secRsub y (atU w d)).coeff j=(secRsub y w).coeff j := by
    have e : secC y (atU w d)=secC y w+(C w.u-C d) := by
      change secV y w-(C w.x*wbar (secV y w) (secW y w)+C d)=
        secV y w-(C w.x*wbar (secV y w) (secW y w)+C w.u)+(C w.u-C d)
      ring
    rw [secRsub,secRsub,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,e,coeff_add,coeff_sub,
      coeff_C,coeff_C,ite_eq_right (by omega),ite_eq_right (by omega),sub_zero,add_zero]
    rfl
  fin_cases i
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact same 11 (by decide)
  · exact same 10 (by decide)
  · exact same 9 (by decide)
  · exact same 7 (by decide)
  · exact same 6 (by decide)
  · exact same 5 (by decide)
  · exact same 3 (by decide)

theorem triangular (y w k : K) (a b : Fin 11 → K)
    (e : ∀ i : Fin 11, 4≤ i.val → a i+k*b i=0) (i : Fin 11) (h : 4≤ i.val) :
    adjusted y w a i.val+k*adjusted y w b i.val=0 := by
  fin_cases i
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact e 4 (by decide)
  · exact e 5 (by decide)
  · exact e 6 (by decide)
  · norm_num [adjusted]
    linear_combination e 7 (by decide)-(algebraMap ℚ K (1/4))*
      (w*e 5 (by decide)+y*e 6 (by decide))
  · exact e 8 (by decide)
  · exact e 9 (by decide)
  · norm_num [adjusted]
    linear_combination e 10 (by decide)-(algebraMap ℚ K (1/8))*
      (w*e 8 (by decide)+y*e 9 (by decide))

theorem change_low (m : Model v y w) (p : w.c≠0) (i : Fin 11) (hi : 4≤ i.val) :
    row y (atU (shift w 1) 0) i.val+
      (w.c⁻¹-1)*row y (atU (shift w 0) 0) i.val=0 := by
  apply triangular _ _ _ _ _ _ i hi
  intro j hj
  rw [independent _ _ _ _ hj,independent _ _ _ _ hj]
  exact equalities m p j hj

theorem change_high (m : Model v y w) (p : w.u≠0) (i : Fin 11)
    (hi : i=1 ∨ i=2 ∨ i=3) :
    row y (atU (shift w 0) 1) i.val+
      (w.u⁻¹-1)*row y (atU (shift w 0) 0) i.val=0 :=
  u_linear m.center (w:=shift w 0) p (high m 1 (by decide)) (high m 2 (by decide))
    (high m 3 (by decide)) i hi

theorem head_zero (m : Model v y w) (u : K) :
    row y (atU (shift w 0) u) 0=0 := by
  have s : (secS y w).coeff 7=0 := congrFun m.solve 0
  change (secS y (atU (shift w 0) u)).coeff 7=0
  rw [high_eq_seven m.center] at s ⊢
  exact s

theorem high_zero (m : Model v y w) (i : Fin 11) (hi : i.val<4) :
    row y (shift w 0) i.val=0 := by
  have e := high m
  fin_cases i
  · exact e 0 (by decide)
  · exact e 1 (by decide)
  · exact e 2 (by decide)
  · change rows y (shift w 0) 3-_*(_*rows y (shift w 0) 1+_*rows y (shift w 0) 2)=0
    rw [e 3 (by decide),e 1 (by decide),e 2 (by decide)]
    ring
  all_goals exact absurd hi (by decide)

#print axioms independent
#print axioms triangular
#print axioms change_low
#print axioms change_high
#print axioms head_zero
#print axioms high_zero
end PoleC
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
