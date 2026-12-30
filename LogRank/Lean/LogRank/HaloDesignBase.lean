module

public import LogRank.RankDesignOptimal

/-! Choose an actual probability distribution by maximizing the covariance
determinant of an orthonormal matrix, also in dimension zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Matrix RankDesign

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

private def laws (X : Type) [Fintype X] : Set (X → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

private theorem compact_laws (X : Type) [Fintype X] : IsCompact (laws X) := by
  have he : laws X = Set.Icc 0 1 ∩ {p | ∑ i, p i = 1} := by
    ext p
    constructor
    · intro hp
      refine ⟨⟨hp.1,fun i => ?_⟩,hp.2⟩
      exact (single_le_sum (f := p) (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2
    exact fun hp => ⟨hp.1.1,hp.2⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

omit [Fintype I] [DecidableEq I] in
private theorem add_atom (M : Matrix X I ℝ) {p : X → ℝ} (hp : p ∈ laws X)
    (i : X) {t : ℝ} (ht : 0 < t) :
    ∃ q ∈ laws X, cov M p + t • vecMulVec (M i) (M i) = (1+t) • cov M q := by
  classical
  let q : X → ℝ := fun j => (p j + if j = i then t else 0) / (1+t)
  have h : 0 < 1+t := by positivity
  refine ⟨q,⟨fun j => div_nonneg (add_nonneg (hp.1 j) (by split <;> positivity)) h.le,?_⟩,?_⟩
  · unfold q
    rw [← Finset.sum_div,sum_add_distrib,hp.2]
    simp [h.ne']
  unfold cov q
  rw [Finset.smul_sum]
  simp only [smul_smul,mul_div_cancel₀ _ h.ne',add_smul,sum_add_distrib,ite_smul,zero_smul]
  simp

theorem design_weights [Nonempty X] (M : Matrix X I ℝ) (hM : Mᵀ * M = 1) :
    ∃ p : X → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (cov M p).PosSemidef ∧ 0 < (cov M p).det ∧
      ∀ i, M i ⬝ᵥ ((cov M p)⁻¹ *ᵥ M i) ≤ Fintype.card I := by
  let u : X → ℝ := fun _ => (Fintype.card X : ℝ)⁻¹
  have hu : u ∈ laws X := by
    unfold u
    refine ⟨fun _ => by positivity,?_⟩
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  have he : cov M u = (Fintype.card X : ℝ)⁻¹ • (1 : Matrix I I ℝ) := by
    rw [← hM]
    ext i j
    simp only [u,cov,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
      ← Finset.mul_sum,Matrix.mul_apply,transpose_apply]
  have hc : Continuous (cov M) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  obtain ⟨p,hp,hm⟩ := (compact_laws X).exists_isMaxOn ⟨_,hu⟩ hc.matrix_det.continuousOn
  have hd : 0 < (cov M p).det := by
    apply lt_of_lt_of_le _ (hm hu)
    change 0 < (cov M u).det
    rw [he,det_smul,det_one]
    positivity
  refine ⟨p,hp.1,hp.2,?_,hd,fun i => leverage hd (M i) ?_⟩
  · refine posSemidef_sum _ fun i _ => PosSemidef.smul ?_ (hp.1 i)
    simpa using posSemidef_vecMulVec_self_star (M i)
  intro t ht
  obtain ⟨q,hq,hq'⟩ := add_atom M hp i ht
  rw [hq',det_smul,det_smul]
  exact mul_le_mul_of_nonneg_left (hm hq) (by positivity)

end LogRank.Halo
