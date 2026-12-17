module

public import ShiftedTriangular

@[expose] public section

/-! Fix the actual determinant by an analytic constant coefficient, leaving
the exact coalescent pivots of the other coordinates unchanged. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

def branchNodes {m : ℕ} (x : Fin m → ℝ) (δ : ℝ) : Fin m → ℝ :=
  fun i => δ*x i

abbrev EulerParam (n : ℕ) := (Fin n → ℝ) × ℝ

def eulerProduct {n : ℕ} (x : Fin (n+1) → ℝ) (z : ℝ × EulerParam n) : ℝ :=
  (∏ i, (coeffPolynomial (Fin.cons z.1 z.2.1)).eval (branchNodes x z.2.2 i)) - 1

theorem eulerProduct_zero_slice {n : ℕ} (x : Fin (n+1) → ℝ) (r : ℝ) (u : Fin n → ℝ) :
    eulerProduct x (r,(u,0)) = r^(n+1)-1 := by
  simp [eulerProduct,branchNodes,coeffPolynomial_at_zero,Finset.prod_const]

theorem eulerProduct_smooth {n : ℕ} (x : Fin (n+1) → ℝ) (u : Fin n → ℝ) :
    ContDiffAt ℝ ω (eulerProduct x) (1,(u,0)) := by
  unfold eulerProduct
  apply ContDiffAt.sub _ contDiffAt_const
  apply contDiffAt_prod
  intro i _
  simp only [coeffPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.mul _ ((contDiff_snd.comp contDiff_snd).contDiffAt.mul contDiffAt_const |>.pow j.val)
  refine Fin.cases ?_ (fun l => ?_) j
  · exact contDiff_fst.contDiffAt
  · change ContDiffAt ℝ ω (fun z : ℝ × EulerParam n => z.2.1 l) (1,(u,0))
    exact ((contDiff_apply ℝ (fun _ => ℝ) l).comp (contDiff_fst.comp contDiff_snd)).contDiffAt

theorem analytic_euler_constant {n : ℕ} (x : Fin (n+1) → ℝ) (u : Fin n → ℝ) :
    ∃ a : EulerParam n → ℝ, a (u,0) = 1 ∧ ContDiffAt ℝ ω a (u,0) ∧
      (∀ᶠ z in 𝓝 (u,0), eulerProduct x (a z,z) = 0) ∧
      (∀ᶠ w in 𝓝 u, a (w,0) = 1) := by
  let m : ℝ := (n+1 : ℕ)
  have hm : m ≠ 0 := by positivity
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 m hm)
  have hA : HasFDerivAt (fun r => eulerProduct x (r,(u,0))) (L : ℝ →L[ℝ] ℝ) 1 := by
    have hD := ((hasDerivAt_id (1 : ℝ)).pow (n+1)).sub_const (1 : ℝ)
    have hD' : HasDerivAt (fun r : ℝ => r^(n+1)-1) m 1 := by simpa [m] using hD
    have hL : L.toContinuousLinearMap = ContinuousLinearMap.toSpanSingleton ℝ m := by
      apply ContinuousLinearMap.ext
      intro r
      simp [L,ContinuousLinearEquiv.smulLeft_apply_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm]
    rw [hL]
    simpa only [eulerProduct_zero_slice] using hD'.hasFDerivAt
  obtain ⟨a,ha,ha',he,H⟩ := regular_zero_graph (eulerProduct x) 1 (u,0)
    (eulerProduct_smooth x u) (by rw [eulerProduct_zero_slice]; simp) L hA
  refine ⟨a,ha,ha',he,?_⟩
  have T : Tendsto (fun w : Fin n → ℝ => ((1 : ℝ),(w,(0 : ℝ)))) (𝓝 u) (𝓝 ((1 : ℝ),(u,0))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  filter_upwards [T.eventually H] with w hw
  exact (hw.mp (by rw [eulerProduct_zero_slice]; simp)).symm

#print axioms IE28.analytic_euler_constant

end
end IE28
