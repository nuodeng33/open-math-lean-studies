module

public import RankCompetition.NR01.ShadowRestrictedDual

/-!
# Disjoint local turns on the two projections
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

namespace Restricted

variable {r d : ℕ} [NeZero n] (F : Restricted n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U V : Finset (Fin r)} {e p : Fin r}

theorem mark (h : F.Center U i) :
    ∃ p, U = insert p (F.A i) ∧ p ∉ F.A i ∧ p ∈ F.A (i-1) ∧ p ∈ F.A (i+1) := by
  obtain ⟨p,hu,hp,he⟩ := F.missing h.1 h.2.2.1
  have hh : U = insert p (F.A i) := by rw [he,insert_erase hu]
  have hn : i-1 ≠ i := fun e => (cyclic_step F.size i).1
    ((sub_add_cancel i 1).symm.trans (congrArg (· + 1) e))
  exact ⟨p,hh,hp,F.entry (by rw [← hh];exact h.2.1) hn,
    F.entry (by rw [← hh];exact h.2.2.2) (cyclic_step F.size i).1.symm⟩

theorem isolated_turn (hn : 35 ≤ n) (h : F.Turn i) (h' : F.dual.Turn i) : False := by
  obtain ⟨U,hU⟩ := h
  obtain ⟨V,hV⟩ := h'
  obtain ⟨p,hup,_,hpi,_⟩ := F.mark hU
  obtain ⟨t,_,ht,hpt,hnt⟩ := F.dual.mark hV
  rw [F.duoff,mem_compl,not_not] at ht
  rw [F.duoff,mem_compl] at hpt hnt
  have he : F.A i = insert t (F.B (i-1)) := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (F.B_left i ht) (by simpa using F.B_right (i-1))
    rw [card_insert_of_notMem hpt,F.B_size,F.cols.1]
  have hsub : F.B (i+1) ⊆ F.A (i-1) := by
    intro k hk
    have h' := F.mem_block.mp hU.2.2.2 (F.B_left (i+1) hk)
    rw [hup,he] at h'
    rcases mem_insert.mp h' with rfl|h'
    · exact hpi
    exact F.B_left _ ((mem_insert.mp h').resolve_left (fun e => hnt (e ▸ hk)))
  rcases F.contact.mp hsub with e'|e'
  · have he' := congrArg (· + 1) e'
    rw [sub_add_cancel] at he'
    exact (cyclic_step F.size i).2 he'
  exact Joint.not_four hn i e'

theorem center_across (h : F.Clean U i) (g : F.Fixed U t)
    (ha : F.B (i-1) ⊆ U.erase t) (hb : F.B (i+1) ⊆ U.erase t) :
    F.dual.Turn i := by
  have ht := F.next_support h.first h.second g
  have htn : t ∉ F.dual.A i := by rw [F.duoff,mem_compl,not_not];exact ht
  have hsub (x y : Fin n) (hy : F.B y ⊆ U.erase t) (hxi : F.B i ⊆ F.A x)
      (hxy : F.B y ⊆ F.A x) (hx : x ∈ F.block U) :
      y ∈ F.dual.block (insert t (F.dual.A i)) := by
    have hn : t ∉ F.B y := fun e => notMem_erase _ _ (hy e)
    have he : F.A x = insert t (F.B y) := by
      symm
      apply eq_of_subset_of_card_le (insert_subset (g.fixed _ hx) hxy)
      rw [card_insert_of_notMem hn,F.B_size,F.cols.1]
    rw [F.dual.mem_block,F.duoff,F.duoff]
    intro k hk
    by_cases e : k = t
    · exact mem_insert.mpr (Or.inl e)
    apply mem_insert_of_mem
    apply mem_compl.mpr
    intro h'
    have h'' := hxi h'
    rw [he] at h''
    exact mem_compl.mp hk ((mem_insert.mp h'').resolve_left e)
  exact ⟨insert t (F.dual.A i),by rw [card_insert_of_notMem htn,F.dual.cols.1],
    hsub i _ ha (F.B_left i) (by simpa using F.B_right (i-1)) h.first,
    F.dual.mem_block.mpr (subset_insert _ _),
    hsub (i+1) _ hb (F.B_right i) (F.B_left _) h.second⟩

end Restricted

end RankCompetition.NR01.Odd.Cubic
