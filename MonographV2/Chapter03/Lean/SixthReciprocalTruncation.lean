import BRowScheme

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000

def shiftH0 (Q V : R[X]) := Q /ₘ V
def shiftR0 (Q V : R[X]) := Q %ₘ V
def shiftH1 (Q V U : R[X]) := (U*shiftH0 Q V) /ₘ V
def shiftR1 (Q V U : R[X]) := (U*shiftH0 Q V) %ₘ V
def shiftH2 (Q V U : R[X]) := (U*shiftH1 Q V U) /ₘ V
def shiftR2 (Q V U : R[X]) := (U*shiftH1 Q V U) %ₘ V
def shiftH3 (Q V U : R[X]) := (U*shiftH2 Q V U) /ₘ V
def shiftR3 (Q V U : R[X]) := (U*shiftH2 Q V U) %ₘ V

theorem reciprocal_division (Q V U : R[X]) (x : R) :
    shiftR0 Q V + C x * shiftR1 Q V U + C (x^2) * shiftR2 Q V U +
       C (x^3) * shiftR3 Q V U + C (x^4) * (U * shiftH3 Q V U) +
       (V-C x*U)*(shiftH0 Q V + C x * shiftH1 Q V U + C (x^2)*shiftH2 Q V U +
        C (x^3)*shiftH3 Q V U) = Q := by
  have h₀ : shiftR0 Q V + V*shiftH0 Q V = Q := modByMonic_add_div _ _
  have h₁ : shiftR1 Q V U + V*shiftH1 Q V U = U*shiftH0 Q V := modByMonic_add_div _ _
  have h₂ : shiftR2 Q V U + V*shiftH2 Q V U = U*shiftH1 Q V U := modByMonic_add_div _ _
  have h₃ : shiftR3 Q V U + V*shiftH3 Q V U = U*shiftH2 Q V U := modByMonic_add_div _ _
  simp only [map_pow]
  linear_combination h₀ + C x*h₁ + C x^2*h₂ + C x^3*h₃

variable [Nontrivial R]

/-- The last, fourth-power, term is not discarded. Its coefficient
vanishes in the selected slots by the actual centered quartic. -/
theorem variable_octic_high {Q V U : R[X]}
    (hQ : Q.natDegree ≤ 20) (hV : Centered V 8) (hU : Centered U 4)
    (x : R) (j : ℕ) (hj : 4 < j ∨ j=3) :
    (Q %ₘ (V-C x*U)).coeff j = (shiftR0 Q V).coeff j +
      x*(shiftR1 Q V U).coeff j+x^2*(shiftR2 Q V U).coeff j+x^3*(shiftR3 Q V U).coeff j := by
  have H0 : (shiftH0 Q V).natDegree ≤ 12 := by
    rw [shiftH0,natDegree_divByMonic _ hV.monic,hV.degree]
    omega
  have H1 : (shiftH1 Q V U).natDegree ≤ 8 := by
    rw [shiftH1,natDegree_divByMonic _ hV.monic,hV.degree]
    have h := natDegree_mul_le (p:=U) (q:=shiftH0 Q V)
    rw [hU.degree] at h
    omega
  have H2 : (shiftH2 Q V U).natDegree ≤ 4 := by
    rw [shiftH2,natDegree_divByMonic _ hV.monic,hV.degree]
    have h := natDegree_mul_le (p:=U) (q:=shiftH1 Q V U)
    rw [hU.degree] at h
    omega
  have H3 : (shiftH3 Q V U).natDegree = 0 := by
    rw [shiftH3,natDegree_divByMonic _ hV.monic,hV.degree]
    have h := natDegree_mul_le (p:=U) (q:=shiftH2 Q V U)
    rw [hU.degree] at h
    omega
  have he : (U*shiftH3 Q V U).coeff j=0 := by
    have hu : U.coeff j=0 := by
      rcases hj with h|rfl
      · exact coeff_eq_zero_of_natDegree_lt (by rw [hU.degree];exact h)
      · exact hU.prev (by decide)
    rw [eq_C_of_natDegree_eq_zero H3,coeff_mul_C,hu,zero_mul]
  have hC : Centered (V-C x*U) 8 := by
    rw [sub_eq_add_neg]
    exact hV.add (by rw [natDegree_neg];have h := natDegree_C_mul_le x U; rw [hU.degree] at h;omega)
  have small (p : R[X]) : (p%ₘV).natDegree ≤ 7 :=
    Nat.le_of_lt_succ (rem_bound hV.monic hV.degree (by decide : 0<8))
  let p := shiftR0 Q V + C x * shiftR1 Q V U + C (x^2) * shiftR2 Q V U +
       C (x^3) * shiftR3 Q V U + C (x^4) * (U * shiftH3 Q V U)
  have hp : p.natDegree ≤ 7 := by
    have h0 : (shiftR0 Q V).natDegree ≤ 7 := small _
    have h1 : (C x * shiftR1 Q V U).natDegree ≤ 7 := (natDegree_C_mul_le ..).trans (small _)
    have h2 : (C (x^2) * shiftR2 Q V U).natDegree ≤ 7 := (natDegree_C_mul_le ..).trans (small _)
    have h3 : (C (x^3) * shiftR3 Q V U).natDegree ≤ 7 := (natDegree_C_mul_le ..).trans (small _)
    have h4 : (C (x^4) * (U * shiftH3 Q V U)).natDegree ≤ 7 :=
      (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (by rw [hU.degree,H3];decide))
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h0 h1)) h2)) h3)) h4)
  have hr := (div_modByMonic_unique _ p hC.monic
    ⟨reciprocal_division Q V U x,degree_lt_of_bound hp hC.monic hC.degree (by decide)⟩).2
  rw [hr]
  simp only [p,coeff_add,coeff_C_mul,he,mul_zero,add_zero]

#print axioms reciprocal_division
#print axioms variable_octic_high
end
end MultiplicationBudget.BRowBridge
