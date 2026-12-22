module

public import StructureCompetition.BinaryMode.OddAxis

/-! Dropping the chosen unit direction after all paired low directions in odd square format. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {n k d : ℕ} {T : Tensor n n} {D : Tensor k n}

namespace SkewSet

variable (P : SkewSet (crossBlock T D) d)

include P in
theorem odd_clamp (hw : Whole T D) (hd : n=2*d+1) :
    ∃ (U : Tensor n n) (z : Domain n), ‖z‖=1 ∧
      (∀ x y, ‖U (x ⊗ₜ[ℝ] y)‖^2 = ‖x‖^2*‖y‖^2-⟪z,x ⊗ₜ[ℝ] y⟫^2) ∧
      energy (T-U) ≤ energy U - energy T + 8*(energy D-1) := by
  obtain ⟨z,hz,hf,hcost⟩ := P.axis_choice hw hd
  let l (i : Option (Twins d)) : Domain n := i.elim z P.low
  let q (i : Option (Twins d)) : ℝ := i.elim 1 (fun j => 1-P.value j)
  have hl : Orthonormal ℝ l := by
    constructor
    · rintro (_|i)
      · exact hz
      · exact P.frames.2.1.1 i
    rintro (_|i) (_|j) ne
    · exact (ne rfl).elim
    · exact (dcomm _ _).trans (hf.2 j)
    · exact hf.2 i
    exact P.frames.2.1.2 (fun e => ne (congrArg some e))
  have ho : ∀ i j, ⟪P.high i,l j⟫=0 := by
    rintro i (_|j)
    · exact hf.1 i
    exact P.frames.2.2 _ _
  have hq : ∀ j y, ⟪joint T D (l j),joint T D y⟫=q j*⟪l j,y⟫ := by
    rintro (_|j) y
    · change ⟪joint T D z,joint T D y⟫=1*⟪z,y⟫
      rw [joint_offset,P.free_zero hw hd hf,inner_zero_left,zero_add,one_mul]
    exact P.low_eigen hw j y
  have hdim : finrank ℝ (Domain n)≤Fintype.card (Option (Twins d))+finrank ℝ (Vec n) := by
    rw [finrank_domain,Fintype.card_option,twins_card,finrank_vec]
    omega
  obtain ⟨U,hu,he⟩ := retain T D P.frames.1 hl ho (P.high_eigen hw) hq P.boost_le hdim
  refine ⟨U,z,hz,?_,?_⟩
  · intro x y
    rw [hu,joint_sq,hw,P.boost_cancel,Fintype.sum_option]
    simp only [l,q,Option.elim_none,Option.elim_some,one_mul]
    ring
  rw [Fintype.sum_option] at he
  change energy (T-U) ≤ energy U-energy T+2*(‖T z‖^2+∑ i, ‖T (P.low i)‖^2) at he
  linarith only [he,hcost,P.low_sum hw,P.odd_cost hw hd rfl]

end SkewSet

theorem defect_energy {U : Tensor n n} {z : Domain n} (hz : ‖z‖=1)
    (h : ∀ x y, ‖U (x ⊗ₜ[ℝ] y)‖^2 = ‖x‖^2*‖y‖^2-⟪z,x ⊗ₜ[ℝ] y⟫^2) :
    energy U = 2*(n:ℝ)-1 := by
  let b := (standard 2).tensorProduct (standard n)
  have e := b.sum_sq_inner_left z
  simp only [b,OrthonormalBasis.tensorProduct_apply',hz,one_pow] at e
  rw [energy_products U (standard 2) (standard n)]
  simp only [h,OrthonormalBasis.norm_eq_one,one_pow,one_mul,Finset.sum_sub_distrib,e]
  simp

theorem defect_global (ho : Odd n) {U : Tensor n n} {z : Domain n} (hz : ‖z‖=1)
    (h : ∀ x y, ‖U (x ⊗ₜ[ℝ] y)‖^2 = ‖x‖^2*‖y‖^2-⟪z,x ⊗ₜ[ℝ] y⟫^2) :
    spectral U=1 ∧ GlobalMinimum U := by
  have he : energy U=capacity n n := by
    rw [defect_energy hz h,capacity,ite_eq_left ⟨rfl,ho⟩]
  have hp : 0<energy U := he.symm ▸ capacity_pos ho.pos
  have ht := (energy_zero_iff U).not.mp hp.ne'
  have hs : spectral U=1 := by
    apply le_antisymm
    · apply (spectral_le_iff ho.pos _ _).mpr
      intro x hx y hy
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [h,hx,hy,one_pow,one_mul]
      exact sub_le_self _ (sq_nonneg _)
    apply (sq_le_sq₀ zero_le_one (spectral_nonneg ho.pos _)).mp
    apply le_of_mul_le_mul_left _ hp
    rw [one_pow,mul_one,he]
    exact he.symm.trans_le (energy_capacity U)
  exact ⟨hs,(global_iff_energy ho.pos le_rfl ht).mpr (by rw [he,hs,one_pow,mul_one])⟩

end
end StructureCompetition.BinaryMode
