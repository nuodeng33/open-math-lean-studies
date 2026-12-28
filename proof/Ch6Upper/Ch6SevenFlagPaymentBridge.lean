module
public import Ch6Upper.Ch6SevenFlagExceptionalHistory

@[expose] public section
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
namespace MF25.SevenFlag
noncomputable section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
variable {K : Type} [Field K] [CharZero K] {V : Space K} {f g p v : K[X]}
  {S : IntermediateField ℚ K} {D : Finset ℕ} {s : Finset K} {z : ℕ}

lemma clean_known_ch6 (hf : Clean V f) (h : Defined S V) (piv : Pivots V D)
    (paid : ∀ j ∈ lower D f.natDegree, f.coeff j ∈ S) : Over S f := by
  apply h.known piv hf.mem
  intro j hj le
  rcases Nat.eq_zero_or_pos j with rfl|pos
  · rw [hf.zero]
    exact S.zero_mem
  rcases le.eq_or_lt with rfl|lt
  · rw [hf.normal.coeff_natDegree]
    exact S.one_mem
  exact paid _ (Finset.mem_filter.mpr ⟨hj,pos,lt⟩)

/-- This version also allows the known factor to have smaller degree. -/
lemma partner_ch6 (hg : Clean V g) (h : Defined S V) (piv : Pivots V D) (hf : Over S f)
    (fn : f ≠ 0) (hv : v ∈ V) (cap : (f*g-v).natDegree ≤ z)
    (paid : ∀ j ∈ free D f.natDegree g.natDegree z, g.coeff j ∈ S) : Over S g := by
  apply over_of_killed
  intro u h₀
  by_contra ne
  have ha := h S le_rfl u g hg.mem
  have hb := h S le_rfl u v hv
  have hprod : f*act u g = act u (f*g-v)+act u v := by
    rw [←act_mul u hf,←act_add,sub_add_cancel]
  have eq : (f*act u g).natDegree = f.natDegree+(act u g).natDegree := natDegree_mul fn ne
  have cover : f.natDegree+(act u g).natDegree ≤ z ∨ f.natDegree+(act u g).natDegree ∈ D := by
    rw [←eq]
    rcases le_or_gt (f*act u g).natDegree z with small|big
    · exact Or.inl small
    right
    have low := degree_act u cap
    have lt : (act u (f*g-v)).natDegree < (act u v).natDegree := by
      have he := natDegree_add_le (act u (f*g-v)) (act u v)
      rw [←hprod] at he
      omega
    have nv : act u v ≠ 0 := by
      intro he
      rw [he,natDegree_zero] at lt
      omega
    rw [hprod,natDegree_add_eq_right_of_natDegree_lt lt]
    exact piv.mem hb nv
  apply (leadingCoeff_ne_zero.mpr ne)
  rw [←coeff_natDegree,coeff_act]
  apply scalar_zero u h₀
  rcases Nat.eq_zero_or_pos (act u g).natDegree with hz|hz
  · rw [hz,hg.zero]
    exact S.zero_mem
  rcases (degree_act u (p := g) le_rfl).eq_or_lt with he|he
  · rw [he,hg.normal.coeff_natDegree]
    exact S.one_mem
  exact paid _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨piv.mem ha ne,hz,he⟩,cover⟩)

theorem record_pair_ch6 (hf : Clean V f) (hg : Clean V g) (h : Defined (generated s) V)
    (piv : Pivots V D) (hv : v ∈ V) (cap : (f*g-v).natDegree ≤ z) :
    ∃ t : Finset K, t.card ≤ s.card + (lower D f.natDegree).card +
      (free D f.natDegree g.natDegree z).card ∧ Defined (generated t) (adjoin V (f*g)) := by
  classical
  let A := (lower D f.natDegree).image f.coeff
  let B := (free D f.natDegree g.natDegree z).image g.coeff
  let t := s ∪ A ∪ B
  have hs : s ⊆ t := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have ht := h.mono (generated_mono hs)
  have fp := clean_known_ch6 hf ht piv (fun _ hj =>
    in_generated (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f.coeff hj))))
  have gp := partner_ch6 hg ht piv fp hf.normal.ne_zero hv cap (fun _ hj =>
    in_generated (Finset.mem_union_right _ (Finset.mem_image_of_mem g.coeff hj)))
  refine ⟨t,?_,ht.extend (fp.mul gp)⟩
  exact (Finset.card_union_le ..).trans (Nat.add_le_add
    ((Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _)) Finset.card_image_le)

#print axioms record_pair_ch6

end
end MF25.SevenFlag
