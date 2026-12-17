module

public import O5LieZero
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-! An all-zero finite jet forces the polynomial observable to vanish
on a short tail of a true polynomial trajectory. -/
open Filter Set MvPolynomial
open scoped Topology BigOperators
namespace MAIS.O5Lie
noncomputable section
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem continuous_eval_poly (Q : MvPolynomial ι ℝ) :
    Continuous (fun x : ι → ℝ => MvPolynomial.eval x Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simpa using (continuous_const : Continuous fun _ : ι → ℝ => r)
  | add p q hp hq =>
    convert hp.add hq using 1
    funext x
    exact map_add (MvPolynomial.eval x) p q
  | mul_X p i hp =>
    convert hp.mul (continuous_apply i) using 1
    funext x
    simp

theorem zero_of_finite_jet (F : ι → MvPolynomial ι ℝ)
    (x : ℝ → ι → ℝ) (Q : MvPolynomial ι ℝ) {η : ℝ} (hη : 0 < η)
    (hc : ContinuousOn x (Icc 0 η))
    (hd : ∀ t ∈ Ioc 0 η, ∀ i, HasDerivAt (fun s => x s i) (MvPolynomial.eval (x t) (F i)) t) :
    ∃ n : ℕ, (∀ j ≤ n, MvPolynomial.eval (x 0) (jet F Q j) = 0) →
      ∃ δ > 0, ∀ t ∈ Icc 0 δ, MvPolynomial.eval (x t) Q = 0 := by
  obtain ⟨n,c,hcEq⟩ := finite_lie_closure F Q
  refine ⟨n,fun hInit => ?_⟩
  let W : ℝ → Fin (n+1) → ℝ := fun t j => MvPolynomial.eval (x t) (jet F Q j)
  let V : ℝ → Fin (n+1) → ℝ := fun t j => MvPolynomial.eval (x t) (jet F Q (j.val+1))
  let coeff : ℝ → ℝ := fun t => ∑ j : Fin (n+1), |MvPolynomial.eval (x t) (c j)|
  have hWcont : ContinuousOn W (Icc 0 η) := by
    apply continuousOn_pi.mpr
    intro j
    exact (continuous_eval_poly _).continuousOn.comp hc (mapsTo_univ _ _)
  have hc' : ContinuousOn coeff (Icc 0 η) := by
    apply continuousOn_finsetSum _
    intro j _
    exact ((continuous_eval_poly _).continuousOn.comp hc (mapsTo_univ _ _)).abs
  obtain ⟨t₀,ht₀,htM⟩ := (isCompact_Icc (a := (0:ℝ)) (b:=η)).exists_isMaxOn
    ⟨0,le_rfl,hη.le⟩ hc'
  let M := max 1 (coeff t₀)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := zero_lt_one.trans_le hM1
  let δ := min η (1/(2*M))
  have hδ : 0 < δ := lt_min hη (by positivity)
  have hδη : δ ≤ η := min_le_left _ _
  have hδM : M*δ < 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right η (1/(2*M))) hM.le).trans_lt ?_
    field_simp
    linarith
  have hincl : Icc (0:ℝ) δ ⊆ Icc 0 η := Icc_subset_Icc le_rfl hδη
  have hv (t : ℝ) (ht : t ∈ Ioc 0 δ) : HasDerivAt W (V t) t := by
    have ht' : t ∈ Ioc (0:ℝ) η := ⟨ht.1,ht.2.trans hδη⟩
    exact hasDerivAt_pi.mpr fun j => jet_chain_rule F x Q (j:ℕ) (hd t ht')
  have hn (t : ℝ) (ht : t ∈ Ioc 0 δ) : ‖V t‖ ≤ M * ‖W t‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M*‖W t‖)).2
    intro j
    by_cases hj : j.val < n
    · let k : Fin (n+1) := ⟨j.val+1, by omega⟩
      change ‖W t k‖ ≤ M*‖W t‖
      exact (norm_le_pi_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _) hM1)
    · have hj' : j.val = n := by have := j.isLt; omega
      change ‖MvPolynomial.eval (x t) (jet F Q (j.val+1))‖ ≤ _
      simp only [hj',hcEq,map_sum,map_mul,Real.norm_eq_abs]
      calc
        _ ≤ ∑ k : Fin (n+1), |MvPolynomial.eval (x t) (c k)| *‖W t‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (W t) k) (abs_nonneg _)
        _ = coeff t * ‖W t‖ := by simp [coeff,Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((htM ⟨ht.1.le,ht.2.trans hδη⟩).trans (le_max_right _ _)) (norm_nonneg _)
  have hW0 : W 0 = 0 := by
    funext j
    exact hInit j (by have := j.isLt; omega)
  have WZ := zero_on_short_interval hδ hM.le hδM (hWcont.mono hincl) hW0 hv hn
  refine ⟨δ,hδ,fun t ht => ?_⟩
  exact congrFun (WZ t ht) (0 : Fin (n+1))

end
end MAIS.O5Lie
#print axioms MAIS.O5Lie.zero_of_finite_jet
