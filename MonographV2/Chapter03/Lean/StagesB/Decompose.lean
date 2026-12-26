module

public import StagesB.Truncate

/-! Reading the four independent coefficient polynomials from a bivariate
family commutes with its evaluation in the mixed square-zero algebra. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial
noncomputable section
set_option maxHeartbeats 1400000

variable {R : Type} [CommRing R]

def atIndex (i : ℕ) (x : D₂ R) : R :=
  match i with
  | 0 => p₀ x
  | 1 => p₁ x
  | 2 => p₂ x
  | _ => p₃ x

lemma coeff_jet (f : (Two R)[X]) (n : ℕ) :
    (p₀ (jet f)).coeff n = ((f.coeff n).coeff 0).coeff 0 ∧
    (p₁ (jet f)).coeff n = ((f.coeff n).coeff 1).coeff 0 ∧
    (p₂ (jet f)).coeff n = ((f.coeff n).coeff 0).coeff 1 ∧
    (p₃ (jet f)).coeff n = ((f.coeff n).coeff 1).coeff 1 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,p₀_add,p₁_add,p₂_add,p₃_add,coeff_add,
      hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hq.1,hq.2.1,hq.2.2.1,hq.2.2.2,and_self]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,jet_C,jet_X,← map_pow,
      p_embed_mul,inject_eq]
    by_cases he : n = j
    · simp [coeff_X_pow,he]
    simp [coeff_X_pow,he]

lemma read_jet (f : (Two R)[X]) (n : ℕ) :
    (atIndex (n%4) (jet f)).coeff n = ((f.coeff n).coeff (n%2)).coeff ((n/2)%2) := by
  obtain ⟨a,b,c,d⟩ := coeff_jet f n
  have h : n%4 ≤ 3 := by omega
  generalize he : n%4 = j at *
  interval_cases j
  · rw [show n%2=0 by omega,show (n/2)%2=0 by omega];exact a
  · rw [show n%2=1 by omega,show (n/2)%2=0 by omega];exact b
  · rw [show n%2=0 by omega,show (n/2)%2=1 by omega];exact c
  rw [show n%2=1 by omega,show (n/2)%2=1 by omega];exact d

end
end MultiplicationBudget.StagesB
