module

public import RankCompetition.NR01.ShadowPerimeterTurn

/-!
# An interval with two vertices and its opposite center
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Perimeter

variable {r d : ℕ} [NeZero n] (F : Perimeter n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {e : Fin n} {U : Finset (Fin r)}

theorem double_block : i ∈ F.dual.dual.block U ↔ i+1 ∈ F.block U := by
  rw [F.dual.dual.mem_block,F.mem_block]
  change (F.A (i+1)).card = r+1-(r+1-d) ∧ F.A (i+1) ⊆ U ↔ (F.A (i+1)).card = d ∧ _
  rw [show r+1-(r+1-d) = d by have := F.dim;omega]

theorem double_turn : F.dual.dual.Turn i ↔ F.Turn (i+1) := by
  simp only [Turn,Center,F.double_block,sub_add_cancel,add_sub_cancel_right,
    show r+1-(r+1-d) = d by have := F.dim;omega]

theorem just_two (h : F.Clean U e) (hl : ¬ F.Turn e) (hr : ¬ F.Turn (e+1)) :
    Stretch (F.block U) (e-1) (e+1) := by
  have ha : e-1 ∉ F.block U := fun h' => hl ⟨U,h.size,h',h.first,h.second⟩
  have hb : e+1+1 ∉ F.block U :=
    fun h' => hr ⟨U,h.size,by rw [add_sub_cancel_right]; exact h.first,h.second,h'⟩
  have he (x y : Fin n) (h' : (x-(e-1)).val = (y-(e-1)).val) : x = y :=
    sub_left_inj.mp (Fin.ext h')
  obtain ⟨h1,h2⟩ := dist_step F.size (e-1)
  rw [sub_add_cancel] at h1 h2

  refine ⟨ha,hb,?_,h2.ge⟩
  intro x hx hx'
  rcases show (x-(e-1)).val = 1 ∨ (x-(e-1)).val = 2 by omega with h'|h'
  · rw [he _ _ (h'.trans h1.symm)]
    exact h.first
  rw [he _ _ (h'.trans h2.symm)]
  exact h.second

theorem center_across (hl : F.dual.regular (i-1)) (hr : F.dual.regular (i+1))
    (h : F.Clean U i) (g : F.Fixed U t)
    (ha : F.B (i-1) ⊆ U.erase t) (hb : F.B (i+1) ⊆ U.erase t) :
    F.dual.Turn i := by
  have ht := F.next_support h.first h.second g h.row
  have htn : t ∉ F.dual.A i := by rw [F.duoff,mem_compl,not_not];exact ht
  have hsub (x y : Fin n) (hyr : F.dual.regular y) (hy : F.B y ⊆ U.erase t) (hxi : F.B i ⊆ F.A x)
      (hxy : F.B y ⊆ F.A x) (hx : x ∈ F.block U) :
      y ∈ F.dual.block (insert t (F.dual.A i)) := by
    have hn : t ∉ F.B y := fun e => notMem_erase _ _ (hy e)
    have he : F.A x = insert t (F.B y) := by
      symm
      apply eq_of_subset_of_card_le (insert_subset (g.fixed _ hx) hxy)
      rw [card_insert_of_notMem hn,F.B_size hyr,F.in_block hx]
    refine F.dual.mem_block.mpr ⟨hyr,?_⟩
    rw [F.duoff,F.duoff]
    intro k hk
    by_cases e : k = t
    · exact mem_insert.mpr (Or.inl e)
    apply mem_insert_of_mem
    apply mem_compl.mpr
    intro h'
    have h'' := hxi h'
    rw [he] at h''
    exact mem_compl.mp hk ((mem_insert.mp h'').resolve_left e)
  exact ⟨insert t (F.dual.A i),by rw [card_insert_of_notMem htn,show (F.dual.A i).card = r+1-d from h.row],
    hsub i _ hl ha (F.B_left i) (by simpa using F.B_right (i-1)) h.first,
    F.dual.mem_block.mpr ⟨h.row,subset_insert _ _⟩,
    hsub (i+1) _ hr hb (F.B_right i) (F.B_left _) h.second⟩

theorem switch (h : F.Clean U i) (hb : F.Band (i-1)) (ha : F.dual.ready (i-1))
    (hi : ¬F.Turn i) (hi' : ¬F.Turn (i+1)) : F.dual.Turn i := by
  have hs := F.just_two h hi hi'
  obtain ⟨t,g,h₁,h₂⟩ := F.close_pair h hs hb ha
  have he := (dist_step F.size (i-1)).2
  rw [sub_add_cancel] at he
  exact F.center_across ha.1 (hb _ (by rw [he];omega)).2 h g h₁ h₂

end Perimeter

end RankCompetition.NR01.Odd.Cubic
