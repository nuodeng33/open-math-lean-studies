module

public import StructureCompetition.BinaryMode.Kernel

/-! The column perpendicular to a lost product is invertible. In particular the tensor is square. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k : ℕ} {T : Tensor m n} {D : Tensor k n}

theorem chosen_expands (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    (hd : D≠0) (u : Vec m) : ‖u‖^2 ≤ ‖row T u‖^2 := by
  by_cases hu : u=0
  · simp [hu,show row T 0=0 from map_zero _]
  obtain ⟨_,v,_,hv⟩ := paired_ties hn hm hw h hd
  have hi := (row_order hn hw h (normalized hu) hv.1).2
  rw [hv.2,row_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
    le_inv_mul_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)),mul_one] at hi
  exact hi

theorem pure_row (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    (hd : D≠0) {u : Vec m} {x : Vec 2} {y : Vec n} (he : row T u=x ⊗ₜ[ℝ] y) :
    T (row T u)=u ∧ offset T D (row T u)=0 := by
  have hs : ‖T (row T u)‖^2=‖row T u‖^2 := by
    have hp := hw x y
    rw [←he,killed_T hn hw h,norm_zero] at hp
    calc
      _ = ‖x‖^2*‖y‖^2 := by linarith only [hp]
      _ = _ := by rw [he,TensorProduct.norm_tmul,mul_pow]
  have ht : T (row T u)=u := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq_real,real_inner_comm u,←row_inner,domain_inner_sq,hs]
    linarith only [chosen_expands hn hm hw h hd u]
  exact ⟨ht,by rw [offset_apply,ht,killed_T hn hw h,show row D 0=0 from map_zero _,
    add_zero,sub_self]⟩

theorem other_column (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    (hd : D≠0) (b : BinaryFrame) {v : Vec n} (hv : T (b 0 ⊗ₜ[ℝ] v)=0)
    (cover : ∀ z,offset T D z=0 → ∃ x : Vec 2,z=x ⊗ₜ[ℝ] v) :
    m=n ∧ Function.Injective (pencil T (b 1)) := by
  let A : Vec m →ₗ[ℝ] Vec n :=
    (part n (b 1)).toLinearMap.comp (ContinuousLinearMap.adjoint T).toLinearMap
  have hker : LinearMap.ker A=⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    change part n (b 1) (row T u)=0 at hu
    have he := split_domain b (row T u)
    rw [hu,tmul_zero,add_zero] at he
    obtain ⟨ht,hz⟩ := pure_row hn hm hw h hd he
    obtain ⟨x,hx⟩ := cover _ hz
    have hp := congrArg (part n (b 0)) hx
    rw [part_apply] at hp
    rw [←ht,he]
    rw [hp,tmul_smul,map_smul,hv,smul_zero]
  have hi := LinearMap.ker_eq_bot.mp hker
  have he : m=n := by
    have hb := LinearMap.finrank_le_finrank_of_injective hi
    rw [finrank_vec,finrank_vec] at hb
    exact le_antisymm hb hm
  have hs : Function.Surjective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_vec,finrank_vec,he])).mp hi
  refine ⟨he,fun y z hyz => ?_⟩
  apply ext_inner_left ℝ
  intro w
  obtain ⟨u,rfl⟩ := hs w
  change ⟪part n (b 1) (row T u),y⟫=⟪part n (b 1) (row T u),z⟫
  rw [part_inner,part_inner,row_inner,row_inner,←pencil_apply,←pencil_apply,hyz]

end
end StructureCompetition.BinaryMode
