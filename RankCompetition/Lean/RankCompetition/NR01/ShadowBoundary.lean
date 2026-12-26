module

public import RankCompetition.NR01.ShadowLocal

/-!
# Listing the boundary of a two-face in pivot order
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace FiveSlice

variable (F : FiveSlice W b) {x y : Points W b} {i j : I}

variable {S : Finset I}

theorem walk (hS : active x.val = insert i (insert j S)) (hx : i ∉ S) (hy : j ∉ S)
    (hne : i ≠ j) :
    ∃ (v : ℕ → Points W b) (d : ℕ → I), v 0 = x ∧ d 0 = i ∧ d 1 = j ∧
      (∀ k, active (v k).val = insert (d k) (insert (d (k+1)) S) ∧
        d k ∉ S ∧ d k ≠ d (k+1)) ∧
      (∀ k, v (k+1) = F.next (v k) (d k) ∧ d (k+2) = F.add (v k) (d k)) := by
  let f : Points W b × I × I → Points W b × I × I :=
    fun p => (F.next p.1 p.2.1,p.2.2,F.add p.1 p.2.1)
  let u (k : ℕ) := f^[k] (x,i,j)
  let v (k : ℕ) := (u k).1
  let d (k : ℕ) := (u k).2.1
  have he (k : ℕ) : u (k+1) = f (u k) := Function.iterate_succ_apply' _ _ _
  have hq (k : ℕ) : d (k+1) = (u k).2.2 := by rw [show d (k+1) = (u (k+1)).2.1 from rfl,he]
  have hf (k : ℕ) : v (k+1) = F.next (v k) (d k) ∧ d (k+2) = F.add (v k) (d k) := by
    constructor
    · unfold v
      rw [he]
    · rw [hq (k+1),he]
  refine ⟨v,d,rfl,rfl,rfl,?_,hf⟩
  have aux (k : ℕ) : active (v k).val = insert (d k) (insert (d (k+1)) S) ∧
      d k ∉ S ∧ d (k+1) ∉ S ∧ d k ≠ d (k+1) := by
    induction k with
    | zero => exact ⟨hS,hx,hy,hne⟩
    | succ k ih =>
      obtain ⟨hA,hn,hn',hne'⟩ := ih
      have hm : d k ∈ active (v k).val := by rw [hA]; simp only [mem_insert]; tauto
      have hout := F.enters hm
      rw [hA] at hout
      rw [(hf k).1,(hf k).2]
      refine ⟨?_,hn',fun hh => hout (mem_insert_of_mem (mem_insert_of_mem hh)),
        fun hh => hout (mem_insert_of_mem (mem_insert.mpr (Or.inl hh.symm)))⟩
      rw [F.exchange hm,hA,erase_insert (by simp [hne',hn]),insert_comm]
  exact fun k => ⟨(aux k).1,(aux k).2.1,(aux k).2.2.2⟩

include F in
theorem closes (hs : S.card = 3) {v : ℕ → Points W b} {d : ℕ → I}
    (he : ∀ k, active (v k).val = insert (d k) (insert (d (k+1)) S) ∧
      d k ∉ S ∧ d k ≠ d (k+1))
    (hf : ∀ k, v (k+1) = F.next (v k) (d k) ∧ d (k+2) = F.add (v k) (d k)) :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ 7 ∧ d m = d 0 ∧ ∀ r < m, ∀ s < r, d r ≠ d s := by
  have hex : ∃ r, ∃ s < r, d r = d s := by
    obtain ⟨r,_,s,_,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f := d)
      (s := range 8) (t := Sᶜ) (by rw [card_range,card_compl,F.labels,hs]; decide)
      (fun k _ => mem_compl.mpr (he k).2.1)
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨s,r,h,e.symm⟩
    exact ⟨r,s,h,e⟩
  let m := Nat.find hex
  have hm : ∀ r < m, ∀ s < r, d r ≠ d s :=
    fun _ hr s hs' eq => Nat.find_min hex hr ⟨s,hs',eq⟩
  have hc : m ≤ 7 := by
    have hi : Set.InjOn d (↑(range m) : Set ℕ) := by
      intro l hl k hk e
      rcases lt_trichotomy l k with h|h|h
      · exact (hm _ (mem_range.mp hk) _ h e.symm).elim
      · exact h
      exact (hm _ (mem_range.mp hl) _ h e).elim
    have hsub : (range m).image d ⊆ Sᶜ := by
      intro l hl
      obtain ⟨k,_,rfl⟩ := mem_image.mp hl
      exact mem_compl.mpr (he k).2.1
    have hle := card_le_card hsub
    rw [card_image_of_injOn hi,card_range,card_compl,F.labels,hs] at hle
    exact hle
  obtain ⟨s,hsm,e⟩ := Nat.find_spec hex
  change s < m at hsm
  change d m = d s at e
  have sep (k : ℕ) : d (k+2) ≠ d k := by
    have hk : d k ∈ active (v k).val := (he k).1.symm ▸ mem_insert_self _ _
    rw [(hf k).2]
    exact fun h => F.enters hk (h.symm ▸ hk)
  have hgap : s + 3 ≤ m := by
    by_contra h
    rcases (show m = s+1 ∨ m = s+2 by omega) with h|h
    · exact (he s).2.2 ((h ▸ e : d (s+1) = d s).symm)
    · exact sep s (h ▸ e)
  refine ⟨m,by omega,hc,?_,hm⟩
  by_cases h : s = 0
  · rwa [h] at e
  let U := insert (d s) S
  have hU : U.card = 4 := by unfold U; rw [card_insert_of_notMem (he s).2.1,hs]
  have hprev (k : ℕ) : insert (d (k+1)) S ⊆ active (v k).val := by
    rw [(he k).1]
    exact subset_insert _ _
  have hvs : U ⊆ active (v s).val := by
    rw [(he s).1]
    exact insert_subset_insert _ (subset_insert _ _)
  have hvp : U ⊆ active (v (s-1)).val := by
    simpa only [show s-1+1=s by omega] using hprev (s-1)
  have hvm : U ⊆ active (v (m-1)).val := by
    simpa only [show m-1+1=m by omega,e] using hprev (m-1)
  obtain ⟨w,_,_,hall⟩ := F.edge_of_four hU hvs
  have hp : v (s-1) ≠ v s := by
    have hv : d (s-1) ∈ active (v (s-1)).val :=
      (he (s-1)).1.symm ▸ mem_insert_self _ _
    simpa only [← (hf (s-1)).1,show s-1+1=s by omega] using (F.linked hv).ne
  have hneq (r : ℕ) (hr : r+1 < m-1) : v (m-1) ≠ v r := by
    intro eq
    have hv : d (m-1) ∈ active (v r).val := by rw [← eq,(he _).1]; exact mem_insert_self _ _
    rw [(he r).1] at hv
    exact (he (m-1)).2.1 ((mem_insert.mp ((mem_insert.mp hv).resolve_left
      (hm _ (by omega) _ (by omega)))).resolve_left (hm _ (by omega) _ hr))
  have hw := (hall _ hvp).resolve_left hp
  have hw' := (hall _ hvm).resolve_left (hneq s (by omega))
  exact (hneq (s-1) (by omega) (hw'.trans hw.symm)).elim

end FiveSlice

end RankCompetition.NR01.Odd.Slice
