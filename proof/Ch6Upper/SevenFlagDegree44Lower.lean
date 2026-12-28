module
public import Ch6Upper.SevenFlagRank45All
public import Ch6Upper.SevenFlagCap45
public import MatrixCertificates.DegreeSixAlgebraic
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget MultiplicationBudget.AlgebraicBoundary MvPolynomial
noncomputable section
attribute [local irreducible] flag44Formal flag44Values flag44Parts

theorem flag44Eval_comp (x : Fin 45→ℝ) (q : MvPolynomial (Fin 45) ℝ) :
    MvPolynomial.eval x (aeval flag44Formal q)=
      MvPolynomial.eval (fun i=>MvPolynomial.eval x (flag44Formal i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,MvPolynomial.aeval_X,MvPolynomial.eval_X,hp]

theorem flag44Output_actual (x : Fin 45→ℝ)
    (h : MvPolynomial.eval x (flag44Formal (Fin.last 44))≠0) :
    (fun i=>MvPolynomial.eval x (flag44Formal i))∈exactOutputs 7 44 := by
  have hc (i : Fin 45) : MvPolynomial.eval x (flag44Formal i)=(flagYPhys x).coeff i.val := by
    unfold flag44Formal
    exact flag44_coordinate_physical x i
  have hd : (flagYPhys x).natDegree=44 := by
    have h₁ := flagYPhys_degree_le x
    have h₂ : (flagYPhys x).coeff 44≠0 := by simpa [hc] using h
    exact le_antisymm h₁ (le_natDegree_of_ne_zero h₂)
  exact ⟨h,flagYPhys x,7,le_rfl,flagYPhys_computes x,hd,hc⟩

/-- The exact modular-Jacobian certificate and actual seven products give
the original unconditional algebraic boundary at degree 44. No sampling
claim or external analytic dominance is used. -/
theorem noIdentity_seven44_actual : NoIdentity 7 44 := by
  intro q hq
  have hAI := Ch6Upper.GenericFiniteFibers.algebraicIndependent_of_jacobian_det_ne_zero
    flag44Formal flag44_exact_rank
  let L := flag44Formal (Fin.last 44)
  let P := MvPolynomial.map (algebraMap ℚ ℝ) q
  have hL : L≠0 := by
    intro h
    have hX : aeval flag44Formal (X (Fin.last 44) : MvPolynomial (Fin 45) ℝ)=0 := by
      simpa [L] using h
    exact (MvPolynomial.X_ne_zero (R := ℝ) (Fin.last 44)) (hAI.eq_zero_of_aeval_eq_zero _ hX)
  have hprod : aeval flag44Formal P*L=0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero]
    by_cases hx : MvPolynomial.eval x L=0
    · rw [hx,mul_zero]
    · have ho := flag44Output_actual x hx
      have hz := hq _ ho
      have he : MvPolynomial.eval x (aeval flag44Formal P)=0 := by
        rw [flag44Eval_comp]
        unfold P
        rw [MvPolynomial.eval_map]
        exact hz
      rw [he,zero_mul]
  have hP := hAI.eq_zero_of_aeval_eq_zero P ((mul_eq_zero.mp hprod).resolve_right hL)
  exact (MvPolynomial.map_injective _ (RingHom.injective (algebraMap ℚ ℝ))) (by simpa only [P,map_zero] using hP)

theorem flag44_generic_finite_and_uniform_actual :
    ∃ C : MvPolynomial (Fin 45) ℝ, C ≠ 0 ∧
      IsOpen {y : Fin 45 → ℝ | MvPolynomial.eval y C ≠ 0} ∧ Dense {y : Fin 45 → ℝ | MvPolynomial.eval y C ≠ 0} ∧
      ∀ y : Fin 45 → ℝ, MvPolynomial.eval y C ≠ 0 →
        ({x : Fin 45 → ℝ | (fun j => MvPolynomial.eval x (flag44Formal j)) = y}).Finite ∧
        (∀ x : Fin 45 → ℝ, (fun j => MvPolynomial.eval x (flag44Formal j)) = y →
          ∀ k : Fin 2, MvPolynomial.eval x (flag44Denominator k) ≠ 0) ∧
        ∃ W : Set (Fin 45 → ℝ), IsOpen W ∧ y ∈ W ∧ W ⊆ {y | MvPolynomial.eval y C ≠ 0} ∧
          ∃ M : ℝ, 0 < M ∧ ∀ y' ∈ W, ∀ x : Fin 45 → ℝ,
            (fun j => MvPolynomial.eval x (flag44Formal j)) = y' →
            (∀ i : Fin 45, |x i| ≤ M) ∧
            (∀ k : Fin 2, MvPolynomial.eval x (flag44Denominator k) ≠ 0 ∧
              |(1:ℝ) / MvPolynomial.eval x (flag44Denominator k)| ≤ M) :=
  flag44_generic_finite_and_uniform_of_checks flag44_all_columns flag44_all_inverse_rows

#print axioms noIdentity_seven44_actual
#print axioms flag44_generic_finite_and_uniform_actual
end
end MF25.SevenFlag
