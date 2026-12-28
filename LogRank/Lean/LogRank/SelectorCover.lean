module

public import LogRank.SelectorRank

/-! Even after removing unnecessary minimal triggers, the response
rank plus the size of an all-true square covers every vertex. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts.Selector

open Finset Address
variable {X : Type} [DecidableEq X] [Fintype X] {g : X → X → Bool}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty X] {c : X ↪ (J → Bool)}

variable {K : Type} [Fintype K] {H : K → Finset (J ⊕ X)}

theorem uses_data {x y v : X} {S : Finset (J ⊕ X)} (h : gates (read c) (word c) v S = false)
    (ha : ∀ i ∈ S, addr g x i ≠ addr g y i) : change v ⊆ S := by
  have ht (j : J) : Sum.inl j ∉ S := fun hj => ha _ hj rfl
  rw [read_control _ _ _ ht] at h
  simpa [change] using h

omit [Fintype K] in
theorem forced (hm : ∀ k, ∃ v, Trigger (gates (read c) (word c) v) (H k))
    {x y : X} (hw : Witness (addr g) (gates (read c) (word c)) H x y) :
    ∃ k, H k = change x := by
  obtain ⟨k,hk,ha⟩ := hw
  obtain ⟨v,hv⟩ := hm k
  have he : H k = change v :=
    Subset.antisymm (hv.2 _ (uses_data hv.1 ha) (trigger_change _ _).1) (uses_data hv.1 ha)
  rw [he,changed] at hk
  have hx : x = v := by simpa using hk
  exact ⟨k,hx.symm ▸ he⟩

theorem unavoidable
    (hm : ∀ k, ∃ v, Trigger (gates (read c) (word c) v) (H k))
    (hd : Describes g (addr g) (gates (read c) (word c)) H) :
    ∃ T : Finset X, (∀ x ∈ T, ∀ y ∈ T, g x y = true) ∧
      Fintype.card X ≤ (bitMatrix (failures (gates (read c) (word c)) H)).rank + T.card := by
  classical
  let S := univ.filter fun x => ∃ k, H k = change x
  refine ⟨Sᶜ,fun x hx y hy => ?_,?_⟩
  · apply Bool.eq_true_of_not_eq_false
    intro h
    rcases hd.2 _ _ h with he|he
    · exact mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,forced hm he⟩)
    exact mem_compl.mp hy (mem_filter.mpr ⟨mem_univ _,forced hm he⟩)
  choose p hp using fun i : ↥S => (mem_filter.mp i.property).2
  let M := bitMatrix (failures (gates (read c) (word c)) H)
  have he : M.submatrix (fun x : ↥S => x.val) p = (1 : Matrix ↥S ↥S ℝ) := by
    ext x y
    simp [M,failures,hp,changed,Matrix.one_apply]
  have hr := M.rank_submatrix_le (fun x : ↥S => x.val) p
  rw [he,Matrix.rank_one,Fintype.card_coe] at hr
  exact (Finset.card_add_card_compl S).symm.le.trans (Nat.add_le_add_right hr _)

end LogRank.Contexts.Selector
