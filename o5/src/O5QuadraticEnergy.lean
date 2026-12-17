module

public import O5QuadraticAC
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Coercivity and exact energy dissipation for every actual quadratic
trajectory, with no convergence/criticality assumption. -/
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy MeasureTheory Filter Set
open scoped Interval Topology
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

omit [DecidableEq G] [DecidableEq I] in
theorem differentiable_quadraticObjective (rate : ℝ) :
    Differentiable ℝ (quadraticObjective (I:=I) (G:=G) rate) := by
  intro p
  have hCE (a b : G) :
      DifferentiableAt ℝ (fun q : Params I G => crossEntropy (quadraticLogits q a b) (a*b)) p := by
    unfold crossEntropy
    have hS : DifferentiableAt ℝ (fun q : Params I G => ∑ c, Real.exp (quadraticLogits q a b c)) p := by
      unfold quadraticLogits
      fun_prop
    have hpos : 0 < ∑ c, Real.exp (quadraticLogits p a b c) :=
      Finset.sum_pos (fun c _ => Real.exp_pos _) Finset.univ_nonempty
    have h := hS.log hpos.ne'
    refine h.sub ?_
    unfold quadraticLogits
    fun_prop
  have hd : DifferentiableAt ℝ (fun q : Params I G => rate*normSq q) p := by
    unfold normSq networkSqNorm parameterSqNorm sqNorm
    fun_prop
  unfold quadraticObjective tableMean
  have hA (a : G) : DifferentiableAt ℝ (fun q : Params I G =>
      ∑ b, crossEntropy (quadraticLogits q a b) (a*b)) p :=
    DifferentiableAt.fun_sum (u := (Finset.univ : Finset G)) (fun b _ => hCE a b)
  have hS := DifferentiableAt.fun_sum (u := (Finset.univ : Finset G)) (fun a _ => hA a)
  have hF : DifferentiableAt ℝ (fun q : Params I G =>
      (∑ a, ∑ b, crossEntropy (quadraticLogits q a b) (a*b)) * ((Fintype.card G:ℝ)^2)⁻¹) p :=
    hS.mul (differentiableAt_const _)
  simpa only [div_eq_mul_inv] using hF.fun_add hd

omit [DecidableEq G] [DecidableEq I] in
theorem continuous_quadraticObjective (rate : ℝ) :
    Continuous (quadraticObjective (I:=I) (G:=G) rate) :=
  (differentiable_quadraticObjective rate).continuous

omit [DecidableEq G] [DecidableEq I] in
theorem quadraticObjective_coercive (rate : ℝ) (p : Params I G) :
    rate*normSq p ≤ quadraticObjective rate p := by
  have hCE (a b : G) : 0 ≤ crossEntropy (quadraticLogits p a b) (a*b) := by
    unfold crossEntropy
    apply sub_nonneg.mpr
    rw [← Real.log_exp (quadraticLogits p a b (a*b))]
    apply Real.log_le_log (Real.exp_pos _)
    exact Finset.single_le_sum (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ _)
  unfold quadraticObjective tableMean
  exact le_add_of_nonneg_left (div_nonneg
    (Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hCE a b))) (sq_nonneg _))

theorem quadratic_energy_deriv {rate : ℝ} {p : ℝ → Params I G} (hp : QuadraticPath rate p)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => quadraticObjective rate (p t)) (-normSq (qVelocity rate (p t))) t := by
  obtain ⟨v,hv,hg⟩ := hp.2 t ht
  have hv' : v = qVelocity rate (p t) := hv.unique (quadratic_path_deriv hp ht)
  let D := fderiv ℝ (quadraticObjective rate) (p t)
  have hD : HasFDerivAt (quadraticObjective rate) D (p t) :=
    ((differentiable_quadraticObjective rate) (p t)).hasFDerivAt
  have he : D v = -normSq v := by
    have h1 := qDirection_of_fderiv hD v
    have h2 := (hg v).unique (hasDerivAt_quadraticObjective rate (p t) v)
    unfold qDirection at h1
    rw [← h2] at h1
    calc
      D v = euclideanCovector (-v) v := h1
      _ = -(euclideanCovector v v) := by
        simp [euclideanCovector,neg_smul,Finset.sum_neg_distrib]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [euclideanCovector_apply_self]
  rw [← hv',← he]
  exact hD.comp_hasDerivAt t hv

theorem quadratic_energy_antitone {rate : ℝ} {p : ℝ → Params I G} (hp : QuadraticPath rate p) :
    AntitoneOn (fun t => quadraticObjective rate (p t)) (Ici 0) := by
  have hcont : ContinuousOn (fun t => quadraticObjective rate (p t)) (Ici 0) :=
    (continuous_quadraticObjective rate).continuousOn.comp hp.1 (mapsTo_univ _ _)
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ)) hcont
  · intro t ht
    rw [interior_Ici] at ht
    exact (quadratic_energy_deriv hp ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(quadratic_energy_deriv hp ht).deriv]
    exact neg_nonpos.mpr (normSq_nonneg _)

theorem quadratic_bounded {rate : ℝ} (hr : 0 < rate)
    {p : ℝ → Params I G} (hp : QuadraticPath rate p) :
    ∀ t ≥ 0, ‖p t‖^2 ≤ quadraticObjective rate (p 0)/rate := by
  intro t ht
  have hE := quadratic_energy_antitone hp (show (0:ℝ) ∈ Ici 0 from (show (0:ℝ) ≤ 0 from le_rfl))
    (show t ∈ Ici 0 from ht) ht
  have hB := quadraticObjective_coercive rate (p t)
  have hC := norm_sq_le_normSq (p t)
  apply (le_div_iff₀ hr).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hC hr.le).trans (hB.trans hE)

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.quadratic_energy_deriv
#print axioms MAIS.O5Regular.quadratic_bounded
