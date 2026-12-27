import FirstPeakOcticLabelsCoefficients
import Mathlib.Tactic.ComputeDegree

/-! The two residual tied polynomials have even degree and no root. The original index 23 is kept independent from all six other labels. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open Polynomial
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 42000

variable {E : Type} [Field E] [CharZero E] {y : Fin 31 → E}

def linear2 (y : Fin 31 → E) :=
  -45*y 28*m27 y+315*y 28*y 29*y 30/8-45*y 25*y 30-45*y 26*y 29

def linear4 (y : Fin 31 → E) :=
  linear2 y+315*m27 y*y 30^2/8-105*y 29*y 30^3/64

def first4 (y : Fin 31 → E) :=
  105*y 28*y 29+195*m27 y*y 30/2-120*y 25-105*y 29*y 30^2/16

def eq2 (y : Fin 31 → E) (x : E) :=
  (105*y 28*y 29-120*y 25)*x^2+(60*y 23+linear2 y)*x+m27 y*short26 y

def eq4 (y : Fin 31 → E) (x : E) :=
  300*y 29*x^4+80*m27 y*x^3+first4 y*x^2+(60*y 23+linear4 y)*x+m27 y*full26 y

def p2 (y : Fin 31 → E) : E[X] :=
  C (-2*short25 y)*X^2+C (linear2 y/60)*X+C (m27 y*short26 y/60)

def p4 (y : Fin 31 → E) : E[X] :=
  C (5*y 29)*X^4+C (4*m27 y/3)*X^3+C (first4 y/60)*X^2+
    C (linear4 y/60)*X+C (m27 y*full26 y/60)

theorem keep (hy : AlgebraicIndependent ℚ y) :
    let z := except23 y
    m27 z≠0 ∧ full26 z≠0 ∧ short26 z≠0 ∧ short25 z≠0 ∧ z 29≠0 := by
  intro z
  obtain ⟨n,q,r,p,w⟩ := nonzero hy
  refine ⟨fun e => n ?_,fun e => q ?_,fun e => r ?_,fun e => p ?_,fun e => w ?_⟩
  all_goals
    have g := congrArg (algebraMap (others y 23) E) e
    simpa (disch := decide) only [m27,full26,short26,short25,z,map_sub,map_add,
      map_div₀,map_mul,map_pow,map_ofNat,map_zero,kept] using g

variable (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) E))
include hy ho

theorem second_tied (x : E) : eq2 y x≠0 := by
  intro g
  let z := except23 y
  obtain ⟨n,_,q,p,_⟩ := keep hy
  have h0 : (p2 z).eval 0≠0 := by
    rw [show (p2 z).eval 0=m27 z*short26 z/60 by simp [p2]]
    exact div_ne_zero (mul_ne_zero n q) (by norm_num)
  have h2 : (p2 z).natDegree=2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · unfold p2;compute_degree!
    rw [show (p2 z).coeff 2=-2*short25 z by
      simp only [p2,coeff_add,coeff_C_mul]
      norm_num [coeff_X_pow,coeff_X,coeff_C]]
    exact mul_ne_zero (by norm_num) p
  apply no_label_root y 23 hy ho (p2 z) h0 (by omega) (by rw [h2];exact even_two) x
  simp (disch := decide) only [p2,linear2,short25,short26,m27,z,map_add,map_sub,
    map_div₀,map_mul,map_pow,map_neg,map_ofNat,aeval_C,aeval_X,kept]
  unfold eq2 linear2 short26 m27 at g
  linear_combination g/60

theorem first_tied (x : E) : eq4 y x≠0 := by
  intro g
  let z := except23 y
  obtain ⟨n,q,_,_,w⟩ := keep hy
  have h0 : (p4 z).eval 0≠0 := by
    rw [show (p4 z).eval 0=m27 z*full26 z/60 by simp [p4]]
    exact div_ne_zero (mul_ne_zero n q) (by norm_num)
  have h4 : (p4 z).natDegree=4 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · unfold p4;compute_degree!
    rw [show (p4 z).coeff 4=5*z 29 by
      simp only [p4,coeff_add,coeff_C_mul]
      norm_num [coeff_X_pow,coeff_X,coeff_C]]
    exact mul_ne_zero (by norm_num) w
  apply no_label_root y 23 hy ho (p4 z) h0 (by omega) (by rw [h4];exact ⟨2,rfl⟩) x
  simp (disch := decide) only [p4,first4,linear4,linear2,m27,full26,z,map_add,map_sub,
    map_div₀,map_mul,map_pow,map_neg,map_ofNat,aeval_C,aeval_X,kept]
  unfold eq4 first4 linear4 linear2 full26 m27 at g
  linear_combination g/60

#print axioms keep
#print axioms second_tied
#print axioms first_tied
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
