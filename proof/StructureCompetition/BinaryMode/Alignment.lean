module

public import StructureCompetition.BinaryMode.CubeWitness

/-! Optimizing the Frobenius inner product against an arbitrary contractive readout. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

def overlap (A B : E →L[ℝ] F) : ℝ :=
  LinearMap.trace ℝ E ((LinearMap.adjoint A.toLinearMap).comp B.toLinearMap)

theorem overlap_basis {ι : Type*} [Fintype ι] (A B : E →L[ℝ] F) (b : OrthonormalBasis ι ℝ E) :
    overlap A B = ∑ i, ⟪A (b i),B (b i)⟫ := by
  rw [overlap,LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply,LinearMap.adjoint_inner_right]
  rfl

theorem energy_sub (A B : E →L[ℝ] F) :
    energy (A-B)=energy A + energy B - 2*overlap A B := by
  let b := stdOrthonormalBasis ℝ E
  rw [energy_basis _ b,energy_basis A b,energy_basis B b,overlap_basis A B b,
    Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ‖A (b i)-B (b i)‖ ^ 2 = _
  rw [norm_sub_sq_real]
  ring

theorem overlap_cycle (T : E →L[ℝ] F) (P : G →L[ℝ] F) (A : E →L[ℝ] G) :
    overlap T (P.comp A)=overlap (T.comp (ContinuousLinearMap.adjoint A)) P := by
  let D := LinearMap.adjoint T.toLinearMap
  change LinearMap.trace ℝ E (D.comp (P.toLinearMap.comp A.toLinearMap)) =
    LinearMap.trace ℝ G ((LinearMap.adjoint (T.toLinearMap.comp
      (LinearMap.adjoint A.toLinearMap))).comp P.toLinearMap)
  rw [LinearMap.adjoint_comp,LinearMap.adjoint_adjoint,←LinearMap.comp_assoc,
    LinearMap.trace_comp_comm',←LinearMap.comp_assoc]

theorem overlap_polar (M P : G →L[ℝ] F) (hp : ∀ x, ‖P x‖≤‖x‖)
    (hd : finrank ℝ G ≤ finrank ℝ F) :
    ∃ Q : G →L[ℝ] F, (∀ x, ‖Q x‖^2=‖x‖^2) ∧ overlap M P ≤ overlap M Q := by
  obtain ⟨b,w,hw,he⟩ := singular_frame M rfl hd
  let Q := frameMap b w (fun _ => 1)
  have hQ (i) : Q (b i)=w i := by
    simp [Q,frameMap_apply,orthonormal_iff_ite.mp b.orthonormal]
  refine ⟨Q,fun x => ?_,?_⟩
  · simpa only [Q,one_pow,mul_one,OrthonormalBasis.sum_sq_inner_right] using frameMap_sq b hw (fun _ => 1) x
  rw [overlap_basis _ _ b,overlap_basis _ _ b]
  apply Finset.sum_le_sum
  intro i _
  have hu := (hp (b i)).trans_eq (b.norm_eq_one _)
  rw [hQ,he,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hw.1,one_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (real_inner_le_norm _ _).trans (by rw [hw.1,one_mul];exact hu)

omit [FiniteDimensional ℝ G] in
theorem projected_alignment (T : E →L[ℝ] F) (A : E →L[ℝ] G) (P : G →L[ℝ] F)
    (hp : ∀ x, ‖P x‖ ≤ ‖x‖) (hd : finrank ℝ (LinearMap.range A.toLinearMap) ≤ finrank ℝ F) :
    ∃ U : E →L[ℝ] F, (∀ x, ‖U x‖^2=‖A x‖^2) ∧ overlap T (P.comp A) ≤ overlap T U := by
  let S := LinearMap.range A.toLinearMap
  let R := P.comp S.subtypeL
  let B : E →L[ℝ] S := A.rangeRestrict
  obtain ⟨Q,hQ,h⟩ := overlap_polar (T.comp (ContinuousLinearMap.adjoint B)) R
    (fun x => hp x) hd
  rw [←overlap_cycle,←overlap_cycle] at h
  exact ⟨Q.comp B,fun x => hQ (B x),h⟩

end
end StructureCompetition.BinaryMode
