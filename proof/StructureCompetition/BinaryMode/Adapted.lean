module

public import StructureCompetition.BinaryMode.ComplexFrame

/-! An orthonormal basis consisting of the missing axis and ordered quarter-turn pairs. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

open scoped InnerProductSpace
variable {n d : ℕ}

abbrev Paired (d : ℕ) := Option (Fin d ⊕ Fin d)

theorem joined_pairs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Fin d → E} (hf : Orthonormal ℝ f) {Q : E →ₗᵢ[ℝ] E}
    (ho : ∀ i j, ⟪f i,Q (f j)⟫=0) :
    Orthonormal ℝ (Sum.elim f (fun i => Q (f i))) := by
  constructor
  · rintro (i|i)
    · exact hf.1 i
    · exact (Q.norm_map (f i)).trans (hf.1 i)
  rintro (i|i) (j|j) hij
  · exact hf.2 (fun e => hij (congrArg Sum.inl e))
  · exact ho i j
  · exact (real_inner_comm (f j) (Q (f i))).trans (ho j i)
  · exact (Q.inner_map_map _ _).trans (hf.2 (fun e => hij (congrArg Sum.inr e)))

theorem orthogonal_axis {ι : Type*} {v : Vec n} (hv : ‖v‖=1)
    {f : ι → (ℝ ∙ v)ᗮ} (hf : Orthonormal ℝ f) :
    Orthonormal ℝ (fun i : Option ι => i.elim v (fun j => (f j : Vec n))) := by
  constructor
  · rintro (_|i)
    · exact hv
    · exact hf.1 i
  rintro (_|i) (_|j) hij
  · exact (hij rfl).elim
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (f j).property
  · exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (f i).property
  · exact hf.2 (fun e => hij (congrArg some e))

theorem adapted_basis {v : Vec n} {J : Vec n →ₗ[ℝ] Vec n} (h : n=2*d+1)
    (hv : ‖v‖=1) (hj : PartialComplex J v) :
    ∃ b : OrthonormalBasis (Paired d) ℝ (Vec n), b none=v ∧ ∀ i,
      J (b (some (.inl i)))=b (some (.inr i)) ∧
      J (b (some (.inr i)))= -b (some (.inl i)) := by
  let _ : Fact (finrank ℝ (Vec n) = 2*d+1) := ⟨(finrank_vec n).trans h⟩
  have hn : v≠0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hd : finrank ℝ (ℝ ∙ v)ᗮ = 2*d := Submodule.finrank_orthogonal_span_singleton hn
  obtain ⟨Q,hQ,ho⟩ := complement_complex hj
  obtain ⟨f,hf,hφ⟩ := rotation_frame ho (show d+d ≤ finrank ℝ (ℝ ∙ v)ᗮ by omega)
  let u := Sum.elim f (fun i => Q (f i))
  let g (i : Paired d) := i.elim v (fun j => (u j : Vec n))
  have hg : Orthonormal ℝ g := orthogonal_axis hv (joined_pairs hf hφ)
  have hc : finrank ℝ (Vec n)=Fintype.card (Paired d) := by
    simp [Paired,h,two_mul]
  have ha : Orthonormal ℝ (Set.univ.domRestrict g) := hg.comp Subtype.val Subtype.val_injective
  obtain ⟨b,hb⟩ := ha.exists_orthonormalBasis_extension_of_card_eq hc
  refine ⟨b,hb none trivial,fun i => ?_⟩
  rw [hb (some (.inl i)) trivial,hb (some (.inr i)) trivial]
  change J (f i)= (Q (f i) : Vec n) ∧ J (Q (f i))= -(f i : Vec n)
  rw [←hQ,←hQ,rotation_square ho]
  exact ⟨rfl,rfl⟩

end
end StructureCompetition.BinaryMode
