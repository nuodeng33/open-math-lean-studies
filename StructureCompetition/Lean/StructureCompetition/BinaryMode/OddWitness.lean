module

public import StructureCompetition.BinaryMode.OrdinaryStability

/-! In odd square size, a unit kernel vector orthogonal to the low directions lies close to the remaining plane. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

private theorem restricted_kernel {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (A : E →L[ℝ] F) (S : Submodule ℝ E)
    (h : finrank ℝ F < finrank ℝ S) : ∃ x, ‖x‖=1 ∧ A x=0 ∧ x∈S := by
  obtain ⟨r,v,hr,hv,hz⟩ := kernel_frame (A.comp S.subtypeL)
  let i : Fin r := ⟨0,by omega⟩
  exact ⟨v i,hv.1 i,hz i,(v i).property⟩

variable {n k d : ℕ} {T : Tensor n n} {D : Tensor k n}
namespace SkewSet
variable (P : SkewSet (crossBlock T D) d)

theorem kernel_perp (hd : n=2*d+1) :
    ∃ x, ‖x‖=1 ∧ T x=0 ∧ ∀ i, ⟪P.low i,x⟫=0 := by
  let S := outside P.low
  have h : Fintype.card (Twins d)+finrank ℝ S=finrank ℝ (Domain n) :=
    outside_rank P.frames.2.1
  rw [twins_card,finrank_domain] at h
  have e : n<finrank ℝ S := by omega
  obtain ⟨x,hx,hz,hv⟩ := restricted_kernel T S ((finrank_vec n).trans_lt e)
  exact ⟨x,hx,hz,mem_outside.mp hv⟩

theorem free_unit (hd : n=2*d+1) : ∃ z, ‖z‖=1 ∧ P.Free z := by
  have h : Fintype.card (Twins d ⊕ Twins d)<finrank ℝ (Domain n) := by
    rw [Fintype.card_sum,twins_card,finrank_domain]
    omega
  obtain ⟨z,hz,ho⟩ := unused_vector (Sum.elim P.high P.low) h
  exact ⟨z,hz,fun i => ho (.inl i),fun i => ho (.inr i)⟩

theorem odd_remainder (hw : Whole T D) (hd : n=2*d+1) {x : Domain n}
    (hx : ‖x‖=1) (hz : T x=0) (ho : ∀ i, ⟪P.low i,x⟫=0) :
    1-2*(energy D-1) ≤ ‖remainderOf P.high P.low x‖^2 := by
  have e := P.high_remainder hw hd ho
  rw [joint_sq,hz,norm_zero,hx,one_pow,zero_pow (by decide : (2:ℕ)≠0),zero_add] at e
  have h (i) : ⟪P.high i,x⟫^2 ≤ 1 := by
    have h' := abs_real_inner_le_norm (P.high i) x
    rw [P.frames.1.1,hx,one_mul] at h'
    simpa only [one_pow] using sq_le_sq.mpr (h'.trans (le_abs_self _))
  have hl : ∑ i, ⟪P.high i,x⟫^2 ≤ P.cost+∑ i, P.value i*⟪P.high i,x⟫^2 := by
    unfold cost
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_of_le_one_right (sub_nonneg.mpr (P.le_one i)) (h i)]
  rw [remainder_sq P.frames.1 P.frames.2.1 P.frames.2.2,hx,one_pow]
  simp only [ho,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,sub_zero]
  linarith only [hl,e,energy_unit D hx,P.odd_cost hw hd rfl]

end SkewSet

end
end StructureCompetition.BinaryMode
