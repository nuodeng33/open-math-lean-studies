module
public import SignCompetition.Artificial
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Topology SignBudget StructureCompetition
namespace SignCompetition.Zero
local instance : NeZero (Pencil.width 0) := ⟨by decide⟩

def artificialLeft : Set (ℝ×ℝ) := (univ:Set ℝ) ×ˢ Iio (-1:ℝ)
def artificialRight : Set (ℝ×ℝ) := (univ:Set ℝ) ×ˢ Ioi (1:ℝ)

private theorem all_side (c:Branch artificial) :
    componentSet (finiteOutput 0 0 ∘ artificial) c⊆artificialLeft ∨
    componentSet (finiteOutput 0 0 ∘ artificial) c⊆artificialRight := by
  have h := isPreconnected_subset_left_or_right (isConnected_componentSet _ c).isPreconnected
    (isOpen_lt continuous_snd continuous_const : IsOpen {p:ℝ×ℝ | p.2 < -1})
    (isOpen_lt continuous_const continuous_snd : IsOpen {p:ℝ×ℝ | 1 < p.2})
    ((componentSet_subset_robustLocus _ c).trans artificial_robust.subset) (by
      ext p
      simp only [mem_inter_iff,mem_ofPred_eq,mem_empty_iff_false,iff_false]
      rintro ⟨_,h,g⟩
      linarith)
  exact h.imp (fun h _ hp=>⟨mem_univ _,h hp⟩) (fun h _ hp=>⟨mem_univ _,h hp⟩)

/-- The actual robust components, not merely two arbitrary slope subsets. -/
theorem artificial_actual_branches :
    ∃ l r : Branch artificial, l≠r ∧
      componentSet (finiteOutput 0 0 ∘ artificial) l=artificialLeft ∧
      componentSet (finiteOutput 0 0 ∘ artificial) r=artificialRight ∧
      ∀ c : Branch artificial,c=l∨c=r := by
  let f := finiteOutput 0 0 ∘ artificial
  obtain ⟨l,hl⟩ := connected_subset_robustLocus_subset_component f
    (show IsConnected artificialLeft from isConnected_univ.prod isConnected_Iio) (by
      rw [show robustLocus f=_ from artificial_robust]
      exact fun _ h=>Or.inl h.2)
  obtain ⟨r,hr⟩ := connected_subset_robustLocus_subset_component f
    (show IsConnected artificialRight from isConnected_univ.prod isConnected_Ioi) (by
      rw [show robustLocus f=_ from artificial_robust]
      exact fun _ h=>Or.inr h.2)
  have hL : componentSet f l=artificialLeft := by
    rcases all_side l with h|h
    · exact Subset.antisymm h hl
    · have hn : ((0,-2):ℝ×ℝ)∈artificialLeft := ⟨mem_univ _,by norm_num⟩
      have hh := (h (hl hn)).2
      norm_num at hh
  have hR : componentSet f r=artificialRight := by
    rcases all_side r with h|h
    · have hn : ((0,2):ℝ×ℝ)∈artificialRight := ⟨mem_univ _,by norm_num⟩
      have hh := (h (hr hn)).2
      norm_num at hh
    · exact Subset.antisymm h hr
  refine ⟨l,r,?_,hL,hR,?_⟩
  · intro h
    rw [h,hR] at hL
    have hh : ((0,-2):ℝ×ℝ)∈artificialRight := hL ▸ (show ((0,-2):ℝ×ℝ)∈artificialLeft from ⟨mem_univ _,by norm_num⟩)
    have hh' := hh.2
    norm_num at hh'
  · intro c
    obtain ⟨p,hp⟩ := componentSet_nonempty f c
    rcases all_side c with h|h
    · exact Or.inl (by by_contra hn; exact disjoint_left.mp (componentSet_disjoint_of_ne f hn) hp (hl (h hp)))
    · exact Or.inr (by by_contra hn; exact disjoint_left.mp (componentSet_disjoint_of_ne f hn) hp (hr (h hp)))

lemma branch_left_slope {c:Branch artificial}
    (hc:componentSet (finiteOutput 0 0 ∘ artificial) c=artificialLeft)
    {z:Params 0} (hz:z∈branchWeights artificial c) : z 1 < 4/3 := by
  obtain ⟨p,hp,rfl⟩ := hz
  rw [hc] at hp
  change 4/3+deadzoneMap p.2<4/3
  have hlt : p.2< -1 := hp.2
  rw [deadzoneMap_of_le hlt.le]
  linarith only [hlt]

lemma branch_right_slope {c:Branch artificial}
    (hc:componentSet (finiteOutput 0 0 ∘ artificial) c=artificialRight)
    {z:Params 0} (hz:z∈branchWeights artificial c) : 4/3 < z 1 := by
  obtain ⟨p,hp,rfl⟩ := hz
  rw [hc] at hp
  change 4/3<4/3+deadzoneMap p.2
  have hgt : 1<p.2 := hp.2
  rw [deadzoneMap_of_ge hgt.le]
  linarith only [hgt]

lemma branch_left_pair {c:Branch artificial}
    (hc:componentSet (finiteOutput 0 0 ∘ artificial) c=artificialLeft)
    (b a:ℝ) (ha:a<4/3) : pair b a∈branchWeights artificial c := by
  refine ⟨(b,a-4/3-1),?_,?_⟩
  · rw [hc]; exact ⟨mem_univ _,by change a-4/3-1< -1; linarith only [ha]⟩
  · change pair b (4/3+deadzoneMap (a-4/3-1))=pair b a
    rw [deadzoneMap_of_le (by linarith : a-4/3-1≤ -1)]
    congr 1
    ring

lemma branch_right_pair {c:Branch artificial}
    (hc:componentSet (finiteOutput 0 0 ∘ artificial) c=artificialRight)
    (b a:ℝ) (ha:4/3<a) : pair b a∈branchWeights artificial c := by
  refine ⟨(b,a-4/3+1),?_,?_⟩
  · rw [hc]; exact ⟨mem_univ _,by change 1<a-4/3+1; linarith only [ha]⟩
  · change pair b (4/3+deadzoneMap (a-4/3+1))=pair b a
    rw [deadzoneMap_of_ge (by linarith : 1≤a-4/3+1)]
    congr 1
    ring

#print axioms artificial_actual_branches
#print axioms branch_left_slope
#print axioms branch_right_slope
end SignCompetition.Zero
