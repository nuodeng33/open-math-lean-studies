module

public import TaylorRays
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! Finite interpolation certifies the analytic leading polynomial in the
physical square chart; exactly m+1 samples suffice at order m. -/
open Filter Topology Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

def rayPolynomial {m : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × ℝ) ℝ) :
    ℝ[X] := ∑ S : Finset (Fin m), monomial S.card
      (M (S.piecewise (fun _ => ((0,1) : ℝ × ℝ)) (fun _ => (1,0))))

theorem rayPolynomial_degree {m : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × ℝ) ℝ) :
    (rayPolynomial M).natDegree ≤ m := by
  unfold rayPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro S _
  exact (Polynomial.natDegree_monomial_le _).trans (by
    simpa only [Finset.card_univ,Fintype.card_fin] using S.card_le_univ)

theorem rayPolynomial_eval {m : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × ℝ) ℝ)
    (τ : ℝ) : (rayPolynomial M).eval τ = M (fun _ => (1,τ)) := by
  classical
  let u : Fin m → ℝ × ℝ := fun _ => (0,1)
  let v : Fin m → ℝ × ℝ := fun _ => (1,0)
  have hs : (fun _ : Fin m => ((1,τ) : ℝ × ℝ)) = (fun i => τ • u i) + v := by
    funext i
    simp [u,v,Prod.smul_mk,smul_eq_mul]
  rw [hs]
  change _ = M.toMultilinearMap _
  rw [MultilinearMap.map_add_univ]
  unfold rayPolynomial
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro S _
  rw [Polynomial.eval_monomial]
  let w : Fin m → ℝ := fun i => if i ∈ S then τ else 1
  have hpiece : S.piecewise (fun i => τ • u i) v =
      (fun i => w i • S.piecewise u v i) := by
    funext i
    by_cases hi : i ∈ S <;> simp [Finset.piecewise,hi,w]
  rw [hpiece,MultilinearMap.map_smul_univ]
  have H : (∏ i, w i) = τ ^ S.card := by
    simp only [w]
    rw [← Finset.prod_filter]
    simp
  simp only [RingHom.id_apply]
  rw [H,smul_eq_mul,mul_comm]
  rfl

theorem ray_polynomial_samples_unique {m : ℕ} (P Q : ℝ[X])
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m)
    (hv : ∀ j : Fin (m+1), P.eval (j.val : ℝ) = Q.eval (j.val : ℝ)) : P = Q := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun j : Fin (m+1) => (j.val : ℝ))
  · intro i j h
    exact Fin.ext (Nat.cast_injective h)
  · intro i
    rw [Polynomial.eval_sub,hv i,sub_self]
  · simp only [Fintype.card_fin]
    exact Nat.lt_succ_of_le ((Polynomial.natDegree_sub_le _ _).trans (max_le hP hQ))

theorem diagonal_lift_of_dense {F H : ℝ × ℝ → ℝ} (m : ℕ)
    (hF : Continuous F) (hH : Continuous H)
    (sF : ∀ (s : ℝ) (x : ℝ × ℝ), F (s • x) = s^m * F x)
    (sH : ∀ (s : ℝ) (x : ℝ × ℝ), H (s • x) = s^m * H x)
    (h : ∀ τ, F (1,τ) = H (1,τ)) : F = H := by
  apply Continuous.ext_on ((dense_compl_singleton (0 : ℝ)).prod (dense_univ : Dense (Set.univ : Set ℝ))) hF hH
  intro x hx
  have hx0 : x.1 ≠ 0 := hx.1
  have hX : x.1 • ((1,x.2/x.1) : ℝ × ℝ) = x := by
    ext
    · simp [Prod.smul_mk,smul_eq_mul]
    · simp [Prod.smul_mk,smul_eq_mul,mul_div_cancel₀ _ hx0]
  rw [← hX,sF,sH,h]

theorem actual_residual_taylor_rays {n : ℕ} (c : Fin (n+1) → ℝ)
    (hc : Function.Injective c) (hc0 : c 0 = 0)
    (g : ℝ × ℝ → Fin n → ℝ)
    (hgraph : ∀ᶠ z in 𝓝 ((1 : Fin n → ℝ),(0,0)),
      actualBorderEq c z = 0 ↔ z.1 = g z.2)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ)
    (hTaylor : HasFPowerSeriesAt (reducedBorder c g) p 0) :
    (∀ k < n+1, ∀ v, p k (fun _ => v) = 0) ∧
    ∀ τ, ∃ a : Fin n → ℝ,
      (∀ j : Fin n, plusCoefficient (confluentOrdered (Fin.cons 1 a) τ) (j.val+1) = 0) ∧
      (rayPolynomial (p (n+1))).eval τ =
        plusCoefficient (confluentMatrix c (0, Fin.cons 1 a, τ)) (n+1) := by
  have H (τ : ℝ) : ∃ a : Fin n → ℝ,
      (∀ j : Fin n, plusCoefficient (confluentOrdered (Fin.cons 1 a) τ) (j.val+1) = 0) ∧
      (∀ k < n+1, p k (fun _ => (1,τ)) = 0) ∧
      p (n+1) (fun _ => (1,τ)) =
        plusCoefficient (confluentMatrix c (0, Fin.cons 1 a, τ)) (n+1) := by
    obtain ⟨a,ha,hlim⟩ := actual_reduced_ray_limit c hc hc0 g hgraph τ
    refine ⟨a,ha,analytic_ray_identifies_coefficients hTaylor (1,τ) _ _ ?_⟩
    simpa only [Prod.smul_mk,smul_eq_mul,mul_one] using hlim
  constructor
  · intro k hk
    have hd : (fun v => p k (fun _ => v)) = fun _ => 0 := by
      apply diagonal_lift_of_dense k
      · exact (p k).cont.comp (continuous_pi fun _ => continuous_id)
      · exact continuous_const
      · intro s v
        simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
          (p k).map_smul_univ (fun _ : Fin k => s) (fun _ : Fin k => v)
      · simp
      · intro τ
        obtain ⟨a,ha,hz,hv⟩ := H τ
        exact hz k hk
    intro v
    exact congrFun hd v
  · intro τ
    obtain ⟨a,ha,hz,hv⟩ := H τ
    exact ⟨a,ha,(rayPolynomial_eval (p (n+1)) τ).trans hv⟩

#print axioms IE28.actual_residual_taylor_rays
#print axioms IE28.ray_polynomial_samples_unique

end
end IE28
