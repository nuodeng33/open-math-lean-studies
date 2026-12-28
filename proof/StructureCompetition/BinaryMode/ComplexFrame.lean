module

public import StructureCompetition.BinaryMode.Parity

/-! Build an adapted orthonormal basis of pairs for an orthogonal skew map. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem unused_vector {ι : Type*} [Fintype ι] (u : ι → E)
    (h : Fintype.card ι < finrank ℝ E) :
    ∃ v : E, ‖v‖=1 ∧ ∀ i, ⟪u i,v⟫=0 := by
  let S := Submodule.span ℝ (Set.range u)
  have hd : finrank ℝ S ≤ Fintype.card ι := finrank_range_le_card u
  have hne : Sᗮ ≠ ⊥ := by
    intro hbot
    have he := S.finrank_add_finrank_orthogonal
    rw [hbot,finrank_bot,add_zero] at he
    omega
  obtain ⟨v,hv,hn⟩ := Sᗮ.ne_bot_iff.mp hne
  refine ⟨_,normalized hn,fun i => ?_⟩
  have he := (Submodule.mem_orthogonal S v).mp hv (u i)
    (Submodule.subset_span (Set.mem_range_self i))
  rw [real_inner_smul_right,he,mul_zero]

section Pairs
variable {J : E →ₗᵢ[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem rotation_skew (h : ∀ v, ⟪J v,v⟫=0) (x y : E) :
    ⟪J x,y⟫= -⟪x,J y⟫ := by
  have e := h (x+y)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,h,h,real_inner_comm x (J y)] at e
  linarith only [e]

omit [FiniteDimensional ℝ E] in
theorem rotation_square (h : ∀ v, ⟪J v,v⟫=0) (x : E) : J (J x) = -x := by
  apply ext_inner_right ℝ
  intro y
  rw [rotation_skew h,J.inner_map_map,inner_neg_left]

theorem rotation_frame (h : ∀ v, ⟪J v,v⟫=0) {d : ℕ} (hd : d+d ≤ finrank ℝ E) :
    ∃ f : Fin d → E, Orthonormal ℝ f ∧ ∀ i j, ⟪f i,J (f j)⟫=0 := by
  induction d with
  | zero =>
    refine ⟨fun _ => 0,⟨?_,?_⟩,?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | succ d ih =>
    obtain ⟨f,hf,ho⟩ := ih (by omega)
    let g : Fin d ⊕ Fin d → E := Sum.elim f (fun i => J (f i))
    obtain ⟨v,hv,hg⟩ := unused_vector g (by simp;omega)
    have h₁ (i) : ⟪f i,v⟫=0 := hg (.inl i)
    have h₂ (i) : ⟪J (f i),v⟫=0 := hg (.inr i)
    refine ⟨Fin.cons v f,⟨?_,?_⟩,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hv
      | succ i => simpa using hf.1 i
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · simp only [Fin.cons_zero,Fin.cons_succ]
        rw [real_inner_comm,h₁]
      · simp only [Fin.cons_zero,Fin.cons_succ,h₁]
      · simp only [Fin.cons_succ]
        exact hf.2 (fun e => hij (congrArg Fin.succ e))
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero,Fin.cons_succ]
      · rw [real_inner_comm,h]
      · rw [real_inner_comm,h₂]
      · rw [real_inner_comm,rotation_skew h,real_inner_comm _ v,h₂,neg_zero]
      · exact ho _ _
end Pairs

end
end StructureCompetition.BinaryMode
