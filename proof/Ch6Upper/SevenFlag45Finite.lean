module
public import Ch6Upper.SevenFlagRank45Sound

@[expose] public section
namespace MF25.SevenFlag
open MvPolynomial
open Ch6Upper.GenericFiniteFibers

/-- Same coefficient interpreter evaluates the original λ polynomial at an
integer weight vector, without expanding the full MvPolynomial. -/
theorem flag44_lambda_eval (x : Fin 45 → ℤ) :
    eval (fun k => (x k:ℝ)) flag44FormalLambda = ((flag44Lambda (A:=ℤ) x : ℤ) : ℝ) := by
  let P := fun (p : MvPolynomial (Fin 45) ℝ) (a : ℤ) => eval (fun k => (x k:ℝ)) p = (a:ℝ)
  have hz : P 0 0 := by simp [P]
  have ho : P 1 1 := by simp [P]
  have hn : P (-1) (-1) := by simp [P]
  have ha : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d) := by
    intro a b c d h1 h2
    unfold P at *
    rw [map_add,h1,h2,Int.cast_add]
  have hm : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d) := by
    intro a b c d h1 h2
    unfold P at *
    rw [map_mul,h1,h2,Int.cast_mul]
  have h : ∀ i, P (MvPolynomial.X i) (x i) := by intro i; simp [P]
  exact flag44Lambda_rel P hz ho hn ha hm MvPolynomial.X x h

theorem flag44_lambda_seed_exact : flag44Lambda flag44Seed = 10 := by decide +kernel

theorem flag44_lambda_ne_zero : flag44FormalLambda ≠ 0 := by
  intro hz
  have h := flag44_lambda_eval flag44Seed
  rw [hz,map_zero,flag44_lambda_seed_exact] at h
  norm_num at h

noncomputable def flag44Denominator (i : Fin 2) : MvPolynomial (Fin 45) ℝ :=
  if i = 0 then flag44FormalLambda else X 26

theorem flag44Denominator_ne_zero (i : Fin 2) : flag44Denominator i ≠ 0 := by
  fin_cases i
  · simpa [flag44Denominator] using flag44_lambda_ne_zero
  · simp [flag44Denominator]

/-- The actual original polynomial chart has finite generic fibers and
locally uniform bounds on all its coordinates and both reciprocal guards.
Only the exact entry-by-entry modular certificate remains to be supplied. -/
theorem flag44_generic_finite_and_uniform_of_checks
    (hc : ∀ j : Fin 45, flag44ColumnCalc flag44Seed j = flag44Cols.getD j.val [])
    (hi : ∀ i : Fin 45, flag44CheckRow i.val = true) :
    ∃ C : MvPolynomial (Fin 45) ℝ, C ≠ 0 ∧
      IsOpen {y : Fin 45 → ℝ | eval y C ≠ 0} ∧ Dense {y : Fin 45 → ℝ | eval y C ≠ 0} ∧
      ∀ y : Fin 45 → ℝ, eval y C ≠ 0 →
        ({x : Fin 45 → ℝ | (fun j => eval x (flag44Formal j)) = y}).Finite ∧
        (∀ x : Fin 45 → ℝ, (fun j => eval x (flag44Formal j)) = y →
          ∀ k : Fin 2, eval x (flag44Denominator k) ≠ 0) ∧
        ∃ W : Set (Fin 45 → ℝ), IsOpen W ∧ y ∈ W ∧ W ⊆ {y | eval y C ≠ 0} ∧
          ∃ M : ℝ, 0 < M ∧ ∀ y' ∈ W, ∀ x : Fin 45 → ℝ,
            (fun j => eval x (flag44Formal j)) = y' →
            (∀ i : Fin 45, |x i| ≤ M) ∧
            (∀ k : Fin 2, eval x (flag44Denominator k) ≠ 0 ∧
              |(1:ℝ) / eval x (flag44Denominator k)| ≤ M) := by
  obtain ⟨C,hn,ho,hd,h⟩ := generic_uniform_rational_bounds_of_jacobian_det_ne_zero
    flag44Formal (flag44_rank_of_checks hc hi) (fun _ : Fin 2 => 1) flag44Denominator flag44Denominator_ne_zero
  refine ⟨C,hn,ho,hd,?_⟩
  intro y hy
  obtain ⟨hf,hden,W,hWo,hyW,M,hM,hbound⟩ := h y hy
  refine ⟨hf,hden,W ∩ {z | eval z C ≠ 0},hWo.inter ho,⟨hyW,hy⟩,Set.inter_subset_right,M,hM,?_⟩
  intro y' hy' x hx
  simpa only [map_one] using hbound y' hy'.1 x hx

#print axioms flag44_lambda_seed_exact
#print axioms flag44_lambda_ne_zero
#print axioms flag44_generic_finite_and_uniform_of_checks
end MF25.SevenFlag
