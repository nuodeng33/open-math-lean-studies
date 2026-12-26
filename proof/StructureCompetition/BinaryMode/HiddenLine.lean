module

public import StructureCompetition.BinaryMode.OtherColumn

/-! A single missing direction accounts for the entire completion in the exceptional case. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k : ℕ} {T : Tensor m n} {D : Tensor k n}
  {b : BinaryFrame} {v : Vec n}

theorem hidden_line (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    (hd : D≠0) (h₁ : ‖v‖=1) (hz : T (b 0 ⊗ₜ[ℝ] v)=0)
    (cover : ∀ z,offset T D z=0 → ∃ x : Vec 2,z=x ⊗ₜ[ℝ] v)
    (q : Vec k) : ∃ c : ℝ, row D q=c • (b 0 ⊗ₜ[ℝ] v) := by
  obtain ⟨x,hx⟩ := cover _ (offset_row_D hn hm hw h q)
  have he := killed_D hn hw h q
  have hi := (other_column hn hm hw h hd b hz cover).2
  rw [hx,binary_frame b x,add_tmul,←smul_tmul',←smul_tmul',map_add,map_smul,map_smul,
    hz,smul_zero,zero_add] at he
  have hne : T (b 1 ⊗ₜ[ℝ] v)≠0 := by
    intro hg
    have : v=0 := hi (hg.trans (map_zero _).symm)
    simp [this] at h₁
  have hu := (smul_eq_zero.mp he).resolve_right hne
  exact ⟨⟪b 0,x⟫,by conv_lhs => rw [hx,binary_frame b x,hu,zero_smul,add_zero,←smul_tmul']⟩

theorem hidden_projection (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    (hd : D≠0) (h₁ : ‖v‖=1) (hz : T (b 0 ⊗ₜ[ℝ] v)=0)
    (cover : ∀ z,offset T D z=0 → ∃ x : Vec 2,z=x ⊗ₜ[ℝ] v) (z : Domain n) :
    D z = ⟪b 0 ⊗ₜ[ℝ] v,z⟫ • D (b 0 ⊗ₜ[ℝ] v) := by
  apply ext_inner_left ℝ
  intro q
  obtain ⟨c,hc⟩ := hidden_line hn hm hw h hd h₁ hz cover q
  rw [real_inner_smul_right,←row_inner,←row_inner,hc,domain_inner_smul,domain_inner_smul,
    domain_inner_sq,TensorProduct.norm_tmul,h₁,b.orthonormal.1]
  ring

theorem one_hidden (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    (hd : D≠0) : energy D=1 := by
  obtain ⟨v,b,h₁,hz,cover⟩ := missing_pair hn hm hw h hd
  let u := b 0 ⊗ₜ[ℝ] v
  have hu : ‖u‖=1 := by simp [u,h₁]
  have hs : ‖D u‖^2=1 := by
    have e := hw (b 0) v
    rw [hz,b.orthonormal.1,h₁,norm_zero] at e
    exact (show ‖D (b 0 ⊗ₜ[ℝ] v)‖^2=1 from by linarith only [e])
  let a := stdOrthonormalBasis ℝ (Domain n)
  have hep (i) : ‖D (a i)‖^2=⟪u,a i⟫^2 := by
    rw [hidden_projection hn hm hw h hd h₁ hz cover,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs,show ‖D (b 0 ⊗ₜ[ℝ] v)‖^2=1 from hs,mul_one]
  rw [energy_basis D a]
  simp_rw [hep]
  rw [a.sum_sq_inner_left,hu,one_pow]

end
end StructureCompetition.BinaryMode
