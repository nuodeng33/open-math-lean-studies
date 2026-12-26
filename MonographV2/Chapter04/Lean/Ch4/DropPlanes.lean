import Ch4.Projective

/-! Identify the image of the degree-drop projectors with all spaces
Π₆ + span P where P ranges over Π₃₁ outside Π₆. -/
namespace MultiplicationBudget.DropUnion.DegreeDrop
open Set
noncomputable section

def low : Submodule ℝ E32 where
  carrier := {x | ∀ i : Fin 33, 7 ≤ i.val → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx _ hi,hy _ hi,add_zero]
  smul_mem' := by
    intro r x hx i hi
    rw [Pi.smul_apply,smul_eq_mul,hx _ hi,mul_zero]

def plane (P : E32) := low ⊔ Submodule.span ℝ ({P} : Set E32)

lemma mem_plane (P : E32) : P ∈ plane P :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

lemma low_le (P : E32) : low ≤ plane P := le_sup_left

lemma plane_le {P Q : E32} (h : P ∈ plane Q) : plane P ≤ plane Q :=
  sup_le (low_le Q) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))

lemma plane_congr {P Q : E32} (h : P-Q ∈ low) : plane P = plane Q := by
  apply le_antisymm
  · apply plane_le
    simpa using (plane Q).add_mem (low_le Q h) (mem_plane Q)
  apply plane_le
  simpa using (plane P).sub_mem (mem_plane P) (low_le P h)

lemma plane_scale (P : E32) {t : ℝ} (ht : t ≠ 0) : plane (t • P) = plane P := by
  apply le_antisymm
  · exact plane_le ((plane P).smul_mem t (mem_plane P))
  apply plane_le
  simpa only [inv_smul_smul₀ ht] using (plane (t • P)).smul_mem t⁻¹ (mem_plane (t • P))

lemma low_trim {P : E32} (h : P ∈ low) : trim P = 0 := by
  ext i
  exact h (index i) (by simp [index])

theorem trim_difference {P : E32} (h : inPi31 P) : P - pad (trim P) ∈ low := by
  intro i hi
  rw [Pi.sub_apply,sub_eq_zero]
  by_cases hk : i.val < 32
  · let j : Fin 25 := ⟨i.val-7,by omega⟩
    have e : index j = i := by apply Fin.ext;simp only [index,j];omega
    rw [← e,pad_index]
    rfl
  have e : i = Fin.last 32 := by apply Fin.ext;simp;omega
  rw [e]
  simpa [pad,inPi31] using h

theorem normalized_plane {P : E32} (h : inPi31 P) (hn : P ∉ low) :
    ∃ Q ∈ DropSphere24, plane P = plane Q := by
  have hd : trim P ≠ 0 := by
    intro he
    have hv := trim_difference h
    have hzero : pad 0 = 0 := by
      funext i
      by_cases hl : 7 ≤ i.val ∧ i.val < 32 <;> simp [pad,hl]
    rw [he,hzero,sub_zero] at hv
    exact hn hv
  let Q := normalize ⟨trim P,hd⟩
  refine ⟨Q.val,Q.property,?_⟩
  change plane P = plane (pad (‖trim P‖⁻¹ • trim P))
  rw [pad_scale,plane_scale _ (inv_ne_zero (norm_ne_zero_iff.mpr hd))]
  exact plane_congr (trim_difference h)

lemma low_basis (i : Fin 33) (hi : i.val < 7) : ebasis i ∈ low := by
  intro j hj
  exact ite_eq_right (by intro he;subst j;omega)

theorem frame_span (P : E32) : Submodule.span ℝ (Set.range (sphereFrame P)) = plane P := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    unfold sphereFrame
    split
    · exact low_le P (low_basis _ (by assumption))
    exact mem_plane P
  apply sup_le
  · intro x hx
    rw [e32_eq_sum_ebasis x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val < 7
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨⟨i.val,by omega⟩,by simp [sphereFrame,hi]⟩
    rw [hx i (by omega),zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  exact Submodule.subset_span ⟨Fin.last 7,by simp [sphereFrame]⟩

theorem drop_plane {P : E32} (h : P ∈ DropSphere24) :
    subspaceOfProj (sphereProj P) = plane P :=
  (subspaceOfProj_projOfFrame (sphereFrame_isFrame8Pi31 h).1).trans (frame_span P)

theorem family_exact :
    subspaceOfProj '' family = plane '' {P : E32 | inPi31 P ∧ P ∉ low} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨P,hP,rfl⟩,rfl⟩
    exact ⟨P,⟨hP.2.1,fun h => trim_ne ⟨P,hP⟩ (low_trim h)⟩,(drop_plane hP).symm⟩
  rintro _ ⟨P,⟨h,h'⟩,rfl⟩
  obtain ⟨Q,hQ,he⟩ := normalized_plane h h'
  exact ⟨sphereProj Q,⟨Q,hQ,rfl⟩,(drop_plane hQ).trans he.symm⟩

theorem family_planes_in_each {P : E32} (h : inPi31 P) (hn : P ∉ low) :
    ∃ A ∈ DropLocusA ∩ DropLocusB ∩ DropLocusC, subspaceOfProj A = plane P := by
  have hm : plane P ∈ subspaceOfProj '' family := by
    rw [family_exact]
    exact ⟨P,⟨h,hn⟩,rfl⟩
  obtain ⟨A,hA,he⟩ := hm
  exact ⟨A,family_in_all_three hA,he⟩

#print axioms low
#print axioms plane
#print axioms mem_plane
#print axioms low_le
#print axioms plane_le
#print axioms plane_congr
#print axioms plane_scale
#print axioms low_trim
#print axioms trim_difference
#print axioms normalized_plane
#print axioms low_basis
#print axioms frame_span
#print axioms drop_plane
#print axioms family_exact
#print axioms family_planes_in_each
end
end MultiplicationBudget.DropUnion.DegreeDrop
