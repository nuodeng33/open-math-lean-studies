module

public import StructureCompetition.MomentComparison.Covariance

/-! All balanced covariances and the mass of noncontact directions in any decomposition. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

namespace Cone

variable {K : Cone E} {p : E} {Z : Sym E}

theorem mixed_covariance (hp : ‖p‖ = 1) (he : 0 < K.error) :
    K.Mixed p Z ↔ K.BalancedCovariance p (Z-atom p) := by
  constructor
  · rintro ⟨n,u,w,hu,hw,hs,hm,hz⟩
    let v := fun i => K.error⁻¹ • (u i - K.inrad • p)
    have hv (i) : u i - K.inrad • p = K.error • v i := (smul_inv_smul₀ he.ne' _).symm
    refine ⟨n,v,w,hw,hs,?_,?_,(shift_covariance hs hm v hv).mp hz⟩
    · simp only [v,smul_comm (w _) (K.error⁻¹),← Finset.smul_sum,balance_shift hs hm,smul_zero]
    · intro i
      have hi : u i = K.inrad • p + K.error • v i := by rw [← hv]; abel
      have hn : ‖u i - K.inrad • p‖ = K.error := by
        apply (sq_eq_sq₀ (norm_nonneg _) he.le).mp
        rw [norm_sub_sq_real,(hu i).1.2,real_inner_smul_right,real_inner_comm p (u i),(hu i).2,
          norm_smul,hp,mul_one,Real.norm_eq_abs,sq_abs]
        nlinarith [K.inrad_sq]
      refine ⟨?_,?_,hi ▸ hu i⟩
      · rw [← inv_mul_cancel₀ he.ne']
        show ‖K.error⁻¹ • (u i - K.inrad • p)‖ = _
        rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr he).le,hn]
      · simp [v,real_inner_smul_right,inner_sub_right,hp,(hu i).2]
  · rintro ⟨n,v,w,hw,hs,hm,hv,heq⟩
    let u := fun i => K.inrad • p + K.error • v i
    have he' : ∑ i, w i • u i = K.inrad • p := by
      simp only [u,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hs,one_smul,
        smul_comm (w _) K.error,← Finset.smul_sum,hm,smul_zero,add_zero]
    have hd (i) : u i - K.inrad • p = K.error • v i := by dsimp [u]; abel
    exact ⟨n,u,w,fun i => (hv i).2.2,hw,hs,he',(shift_covariance hs he' v hd).mpr heq⟩

theorem all_covariances (hp : ‖p‖ = 1) (hw : K.miss p = K.error)
    (he : 0 < K.error) (hs : K.error^2 < 1/2) :
    Z ∈ K.moments ∧ nuclear (Z-atom p) = K.ratio ↔ K.BalancedCovariance p (Z-atom p) :=
  (optimal_iff hp hw hs).trans (mixed_covariance hp he)

/-- Inactive atoms can be selected in any decomposition, including unnormalized
outputs. We bound their total trace, so adding zero atoms has no effect. -/
theorem inactive_mass {ι : Type*} [Fintype ι] {u : ι → E} {w : ι → ℝ}
    (hp : ‖p‖ = 1) (hw : K.miss p = K.error) (hs : K.error^2 ≤ 1/2)
    (hu : ∀ i, u i ∈ K.carrier) (hw' : ∀ i, 0 ≤ w i)
    {ε δ : ℝ} (hd : 0 < δ)
    (he : nuclear (second w u - atom p) ≤ K.ratio + ε)
    (S : Finset ι) (hS : ∀ i ∈ S, ⟪p,u i⟫^2 ≤ (1-δ)*K.inrad^2*‖u i‖^2) :
    ∑ i ∈ S, w i*‖u i‖^2 ≤ ε / δ := by
  have hx := (K.excess_control hp hw (second_mem hw' hu) he hs).1
  rw [second,map_sum] at hx
  simp only [map_smul,smul_eq_mul,observe_atom] at hx
  rw [le_div_iff₀ hd,Finset.sum_mul]
  apply le_trans _ hx
  refine le_trans (b := ∑ i ∈ S, w i * quad (K.candidate p) (u i)) ?_ ?_
  · refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hw' i)
    rw [K.candidate_quad,le_sub_comm,div_le_iff₀ K.denominator_pos]
    have h := hS i hi
    rw [K.inrad_sq] at h
    linarith only [h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun i _ _ => mul_nonneg (hw' i) ((K.candidate_dual hp hw).2.1 _ (hu i))

end Cone

end

end StructureCompetition.MomentComparison
