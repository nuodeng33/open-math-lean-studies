module

public import StructureCompetition.BinaryMode.Area

/-! All vectors in the tie space share a single second factor. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k : ℕ} {T : Tensor m n} {D : Tensor k n}

theorem leg_injective (n : ℕ) {x : Vec 2} (hx : ‖x‖=1) : Function.Injective (leg n x) := by
  intro v w h
  have he := congrArg (part n x) h
  simp only [leg_apply,part_apply,real_inner_self_eq_norm_sq,hx,one_pow,one_smul] at he
  exact he

theorem block_parts (hw : Whole T D) (b : BinaryFrame)
    {z : Domain n} (hz : offset T D z=0) :
    upperBlock b (offset T D) (part n (b 0) z)=0 ∧
    upperBlock b (offset T D) (part n (b 1) z)=0 := by
  let K := upperBlock b (offset T D)
  let x := part n (b 0) z
  let y := part n (b 1) z
  have he : -(b 1 ⊗ₜ[ℝ] K x) + b 0 ⊗ₜ[ℝ] K y=0 := by
    conv at hz =>
      lhs
      rw [split_domain b z,map_add,block_zero b (offset_symm T D) (offset_null hw),
        block_one b (offset_symm T D) (offset_null hw)]
    exact hz
  have h₁ := congrArg (part n (b 1)) he
  have h₀ := congrArg (part n (b 0)) he
  have h10 : ⟪b 1,b 0⟫=0 := b.orthonormal.2 (by decide)
  have h01 : ⟪b 0,b 1⟫=0 := b.orthonormal.2 (by decide)
  simp only [map_add,map_neg,map_zero,part_apply,real_inner_self_eq_norm_sq,
    OrthonormalBasis.norm_eq_one,h10,h01,one_pow,one_smul,zero_smul,neg_zero,zero_add,
    add_zero,neg_eq_zero] at h₁ h₀
  exact ⟨h₁,h₀⟩

theorem kernel_product (hn : 0<n) (hm : n≤m) (hw : Whole T D)
    (h : ThirdOrder T) (hd : D≠0) :
    ∃ v : Vec n, ‖v‖=1 ∧ ∀ z, offset T D z=0 → ∃ x : Vec 2, z=x ⊗ₜ[ℝ] v := by
  obtain ⟨_,w,_,_,he⟩ := paired_ties hn hm hw h hd
  have hne : row D w≠0 := by intro hzw; simp [hzw] at he
  obtain ⟨b,hb⟩ := nonzero_leg hne
  let y := part n (b 0) (row D w)
  let v := ‖y‖⁻¹ • y
  have hv : ‖v‖=1 := normalized hb
  have hy := (block_parts hw b (offset_row_D hn hm hw h w)).1
  have hv' : upperBlock b (offset T D) v=0 := by
    rw [show v=‖y‖⁻¹ • y from rfl,map_smul,show upperBlock b (offset T D) y=0 from hy,
      smul_zero]
  refine ⟨v,hv,fun z hz => ?_⟩
  obtain ⟨h₀,h₁⟩ := block_parts hw b hz
  have h0 := kernel_line hn hm hw h hd b hv' hv h₀
  have h1 := kernel_line hn hm hw h hd b hv' hv h₁
  refine ⟨⟪v,part n (b 0) z⟫ • b 0+⟪v,part n (b 1) z⟫ • b 1,?_⟩
  conv_lhs => rw [split_domain b z]
  rw [add_tmul,←smul_tmul',←smul_tmul',←tmul_smul,←tmul_smul,←h0,←h1]

theorem missing_pair (hn : 0<n) (hm : n≤m) (hw : Whole T D)
    (h : ThirdOrder T) (hd : D≠0) :
    ∃ (v : Vec n) (b : BinaryFrame), ‖v‖=1 ∧ T (b 0 ⊗ₜ[ℝ] v)=0 ∧
      ∀ z, offset T D z=0 → ∃ x : Vec 2, z=x ⊗ₜ[ℝ] v := by
  obtain ⟨v,hv,hz⟩ := kernel_product hn hm hw h hd
  obtain ⟨_,w,_,_,he⟩ := paired_ties hn hm hw h hd
  obtain ⟨x,hx⟩ := hz (row D w) (offset_row_D hn hm hw h w)
  rw [hx,TensorProduct.norm_tmul,hv,mul_one] at he
  have hx' : ‖x‖=1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (one_pow 2).symm)
  obtain ⟨b,hb⟩ := basis_at (finrank_vec 2) 0 hx'
  exact ⟨v,b,hv,by rw [hb,←hx,killed_D hn hw h],hz⟩

end
end StructureCompetition.BinaryMode
