module

public import StructureCompetition.BinaryMode.Retain

/-! A largest singular plane of an alternating map, including the zero operator. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem operator_contact (A : E →L[ℝ] E) (hd : 0<finrank ℝ E) :
    ∃ x : E, ‖x‖=1 ∧ ∀ y, ‖A y‖ ≤ ‖A x‖*‖y‖ := by
  let b := stdOrthonormalBasis ℝ E
  have hs : (Metric.sphere (0:E) 1).Nonempty :=
    ⟨b ⟨0,hd⟩,by simp⟩
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn hs
    A.continuous.norm.continuousOn
  refine ⟨x,by simpa using hx,fun y => ?_⟩
  by_cases hy : y=0
  · simp [hy]
  have h : ‖A (‖y‖⁻¹ • y)‖ ≤ ‖A x‖ :=
    hm (show ‖y‖⁻¹ • y ∈ Metric.sphere (0:E) 1 by simp [normalized hy])
  have hp := norm_pos_iff.mpr hy
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp,mul_comm] at h
  exact h

theorem skew_plane {K : E →L[ℝ] E} (hd : 2≤finrank ℝ E)
    (hk : ∀ x y, ⟪K x,y⟫= -⟪x,K y⟫) :
    ∃ u v : E, ‖u‖=1 ∧ ‖v‖=1 ∧ ⟪u,v⟫=0 ∧ K u=‖K u‖ • v ∧
      K v=-(‖K u‖ • u) ∧ ∀ x, ‖K x‖≤‖K u‖*‖x‖ := by
  obtain ⟨u,hu,hm⟩ := operator_contact K (by omega)
  by_cases hz : K u=0
  · obtain ⟨v,hv,ho⟩ := unused_vector (fun _ : Fin 1 => u) (by simp;omega)
    have hv' : K v=0 := norm_le_zero_iff.mp ((hm v).trans_eq (by rw [hz,norm_zero,zero_mul]))
    exact ⟨u,v,hu,hv,ho 0,by simp [hz],by simp [hz,hv'],hm⟩
  let v := ‖K u‖⁻¹ • K u
  have he : K u=‖K u‖ • v := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _).symm
  have hsat : ∀ y, ‖K y‖^2≤‖K u‖^2*‖y‖^2 := by
    intro y
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm y) 2
  have ho : ⟪u,v⟫=0 := by
    unfold v
    rw [real_inner_smul_right]
    have h := hk u u
    rw [real_inner_comm u (K u)] at h
    rw [show ⟪u,K u⟫=0 by linarith only [h],mul_zero]
  refine ⟨u,v,hu,normalized hz,ho,he,?_,hm⟩
  apply ext_inner_right ℝ
  intro y
  have h := saturated_inner hsat (x := u) (by rw [hu,one_pow,mul_one]) y
  rw [hk,inner_neg_left,real_inner_smul_left]
  rw [real_inner_smul_left,h]
  field_simp [norm_ne_zero_iff.mpr hz]

end
end StructureCompetition.BinaryMode
