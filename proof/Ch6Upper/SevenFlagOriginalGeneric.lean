module
public import Ch6Upper.SevenFlagDegree44Actual
public import Ch6Upper.SevenFlagHistoryPack

@[expose] public section

namespace MF25.SevenFlag
open MvPolynomial MultiplicationBudget MultiplicationBudget.AlgebraicBoundary Ch6Upper.GenericFiniteFibers
noncomputable section
attribute [local irreducible] flag44Values flag44Parts flag44Formal flag44FormalLambda

theorem flag44_formal_values_real (x : Fin 45→ℝ) :
    (fun i => MvPolynomial.eval x (flag44Formal i))=flag44Values x := by
  funext i
  unfold flag44Formal
  rw [flag44_coordinate_physical,flag44Values_coeff]

theorem flag44_formal_lambda_real (x : Fin 45→ℝ) :
    MvPolynomial.eval x flag44FormalLambda=flag44Lambda x := by
  let P := fun (p : MvPolynomial (Fin 45) ℝ) (a : ℝ) => MvPolynomial.eval x p = a
  have h0 : P 0 0 := map_zero _
  have h1 : P 1 1 := map_one _
  have hn : P (-1) (-1) := by simp [P]
  have ha : ∀ ⦃a b c d⦄, P a b → P c d → P (a+c) (b+d) := by
    intro a b c d h h'; unfold P at *; rw [map_add,h,h']
  have hm : ∀ ⦃a b c d⦄, P a b → P c d → P (a*c) (b*d) := by
    intro a b c d h h'; unfold P at *; rw [map_mul,h,h']
  have hi : ∀ i : Fin 45, P (X i) (x i) := by intro i; simp [P]
  unfold flag44FormalLambda
  exact flag44Lambda_rel P h0 h1 hn ha hm X x hi

/-- The original degree-44 flag is exhaustive on one generic target locus,
and all actual scalar coordinates and both original reciprocal guards are
uniformly bounded there locally. Every quantifier ranges over the genuine
printed 45-coordinate map, not an arbitrary larger parameterization. -/
theorem original_seven44_generic_chart_finite_uniform :
    ∃ C : MvPolynomial (Fin 45) ℝ, C≠0 ∧
      IsOpen {y : Fin 45→ℝ | MvPolynomial.eval y C≠0} ∧
      Dense {y : Fin 45→ℝ | MvPolynomial.eval y C≠0} ∧
      ∀ y : Fin 45→ℝ, MvPolynomial.eval y C≠0 →
        (y∈exactOutputs 7 44 → flag44HasChart y) ∧
        ({x : Fin 45→ℝ | flag44Values x=y}).Finite ∧
        (∀ x : Fin 45→ℝ, flag44Values x=y → flag44Lambda x≠0 ∧ x 26≠0) ∧
        ∃ W : Set (Fin 45→ℝ), IsOpen W ∧ y∈W ∧ W⊆{y' | MvPolynomial.eval y' C≠0} ∧
          ∃ M : ℝ, 0<M ∧ ∀ y'∈W,∀ x : Fin 45→ℝ,flag44Values x=y' →
            (∀ i : Fin 45, |x i|≤M) ∧
            flag44Lambda x≠0 ∧ |1/flag44Lambda x|≤M ∧ x 26≠0 ∧ |1/x 26|≤M := by
  obtain ⟨q,hq,hchart⟩ := actual_flag_chart_generic
  obtain ⟨A,hA,_,_,hfinite⟩ := flag44_generic_finite_and_uniform_actual
  let C := A*MvPolynomial.map (algebraMap ℚ ℝ) q
  have hqR : MvPolynomial.map (algebraMap ℚ ℝ) q≠0 := by
    intro h
    exact hq ((MvPolynomial.map_injective _ (RingHom.injective (algebraMap ℚ ℝ))) (by simpa only [map_zero] using h))
  have hC : C≠0 := mul_ne_zero hA hqR
  obtain ⟨ho,hd⟩ := isOpen_and_dense_nonzero_locus hC
  refine ⟨C,hC,ho,hd,?_⟩
  intro y hy
  have hab : MvPolynomial.eval y A≠0 ∧ MvPolynomial.aeval y q≠0 := by
    unfold C at hy
    rw [map_mul,MvPolynomial.eval_map] at hy
    exact mul_ne_zero_iff.mp hy
  obtain ⟨hf,hden,W,hWo,hyW,_,M,hM,hbounds⟩ := hfinite y hab.1
  refine ⟨hchart y hab.2,?_,?_,W∩{y' | MvPolynomial.eval y' C≠0},hWo.inter ho,
    ⟨hyW,hy⟩,Set.inter_subset_right,M,hM,?_⟩
  · simpa only [flag44_formal_values_real] using hf
  · intro x hx
    have hx' : (fun i=>MvPolynomial.eval x (flag44Formal i))=y := by rw [flag44_formal_values_real,hx]
    have h0 := hden x hx' 0
    have h1 := hden x hx' 1
    simp [flag44Denominator,flag44_formal_lambda_real] at h0 h1
    exact ⟨h0,h1⟩
  · intro z hz x hx
    have hx' : (fun i=>MvPolynomial.eval x (flag44Formal i))=z := by rw [flag44_formal_values_real,hx]
    obtain ⟨hcoords,hrecip⟩ := hbounds z hz.1 x hx'
    have h0 := hrecip 0
    have h1 := hrecip 1
    simp [flag44Denominator,flag44_formal_lambda_real] at h0 h1
    exact ⟨hcoords,h0.1,by simpa only [one_div,abs_inv] using h0.2,h1.1,by simpa only [one_div,abs_inv] using h1.2⟩

#print axioms original_seven44_generic_chart_finite_uniform
end
end MF25.SevenFlag
