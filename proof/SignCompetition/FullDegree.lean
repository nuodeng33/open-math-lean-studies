module

public import SignCompetition.Seed

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Polynomial SignBudget
namespace SignCompetition.Four

/-- On the line to a single nonvanishing witness, the exceptional parameters
are roots of a nonzero univariate polynomial. -/
private theorem dense_eval_ne_zero {ι : Type*} (f : MvPolynomial ι ℝ) (w : ι → ℝ)
    (hw : MvPolynomial.eval w f ≠ 0) : Dense {z : ι → ℝ | MvPolynomial.eval z f ≠ 0} := by
  intro z
  apply mem_closure_iff.mpr
  intro U hU hz
  let g : ι → Poly := fun i => C (z i) + X * C (w i - z i)
  let u : ℝ → ι → ℝ := fun t i => (g i).eval t
  have hu : Continuous u := continuous_pi fun i => (g i).continuous
  have h₀ : u 0 = z := by funext i; simp [u, g]
  have h₁ : u 1 = w := by funext i; simp [u, g]
  let p : Poly := MvPolynomial.eval₂ C g f
  have he (t : ℝ) : p.eval t = MvPolynomial.eval (u t) f := by
    have hc : (evalRingHom t).comp C = RingHom.id ℝ := by
      apply RingHom.ext
      intro r
      exact eval_C
    change evalRingHom t (MvPolynomial.eval₂ C g f) = _
    rw [MvPolynomial.eval₂_comp_left, hc, MvPolynomial.eval₂_id]
    rfl
  have hp : p ≠ 0 := by
    intro h
    apply hw
    rw [← h₁, ← he, h, eval_zero]
  have hinf : (u ⁻¹' U).Infinite := infinite_of_mem_nhds (0 : ℝ)
    ((hU.preimage hu).mem_nhds (show u 0 ∈ U by rwa [h₀]))
  obtain ⟨t, ht, hne⟩ := hinf.exists_notMem_finite (finite_setOfPred_isRoot hp)
  refine ⟨u t, ht, ?_⟩
  change MvPolynomial.eval (u t) f ≠ 0
  rw [← he]
  exact hne

/-- Arbitrarily small changes of the raw weights can attain full degree. -/
theorem full_dense : Dense {z : Params 4 | (program 4 z).coeff 16 ≠ 0} := by
  let w : Params 4 := seed 1 0 0 0 0 0 0 0
  have hw : program 4 w = X^16 := by
    apply Polynomial.funext
    intro x
    unfold w
    rw [seed_eval]
    simp [model, shape, high, low, ← pow_mul]
  simp_rw [program_coeff]
  apply dense_eval_ne_zero _ w
  rw [← program_coeff, hw]
  simp

/-- Input and output negation preserve the budget and reverse the even
top coefficient. -/
theorem reflect {p : Poly} (hp : Feasible 4 p) :
    ∃ q : Poly, Feasible 4 q ∧ q.coeff 16 = -p.coeff 16 ∧
      ∀ x : ℝ, q.eval x = -p.eval (-x) := by
  have hX : Feasible 0 (-X) :=
    ⟨_, .start, (degreeLE ℝ 1).neg_mem Built.start.x_mem⟩
  obtain ⟨S, hS, h⟩ := hX.comp hp
  refine ⟨-(p.comp (-X)), ⟨S, hS, S.neg_mem h⟩, ?_, ?_⟩
  · rw [coeff_neg, show (-X : Poly) = C (-1) * X by simp, comp_C_mul_X_coeff]
    norm_num
  · intro x
    simp [eval_comp]

end SignCompetition.Four
