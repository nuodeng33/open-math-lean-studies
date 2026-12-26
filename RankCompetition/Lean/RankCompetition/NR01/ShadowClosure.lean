module

public import RankCompetition.NR01.ShadowArc

/-!
# Only one pair of terminal rows can enclose an adjacent block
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

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)} {e : Fin n}

theorem past_start {a i : Fin n} (h : i ≠ a) : 0 < (i-a).val := by
  by_contra! he
  apply h
  exact sub_eq_zero.mp (Fin.ext (by rw [Fin.val_zero];omega))

theorem interval_limit (hu : U.card = d+1) (h : Stretch (F.block U) a b) (he : F.B e ⊆ U) :
    (e-a).val ≤ (b-a).val := by
  obtain ⟨h1,h2,h3,h4⟩ := h.ends F.size
  obtain ⟨t,c,g⟩ := F.gate hu (show F.boundary U a from Or.inr ⟨h1,h.before⟩)
  obtain ⟨s,l,g'⟩ := F.gate hu (show F.boundary U b from Or.inl ⟨h3,h.after⟩)
  have hmin : 0 < slack n a (a+1+1) := by
    apply ((upper n F.size).nonneg _ _).lt_of_ne
    intro e'
    rcases (zero_at F.size).mp e'.symm with e|e
    · exact (cyclic_step F.size _).2 e.symm
    exact (cyclic_step F.size _).1 e.symm
  have he' : slack n b (b-1) = Real.cos (theta n) - Real.cos (3*theta n) := by
    rw [← next_slack (b-1),sub_add_cancel,slack_swap]
  have hpos : 0 < slack n b (b-1) := by rw [he',← next_slack a]; exact hmin
  have hl := F.push_side g h1 (Or.inr rfl) (Or.inl rfl) (cyclic_step F.size _).1.symm
  have hr := F.push_side g' h3 (Or.inl rfl) (Or.inr rfl) (cyclic_step F.size _).1
  exact interval_rows F.size ((by decide : 0 < 2).trans_le h.len)
    (F.expands g hl h1 h2 h2 (next_slack a) hmin he) (F.expands g' hr h1 h2 h4 he' hpos he)

theorem block_inside (hu : U.card = d+1) (h : Stretch (F.block U) a b) :
    i ∈ F.block U ↔ 0 < (i-a).val ∧ (i-a).val ≤ (b-a).val := by
  constructor
  · intro hi
    exact ⟨past_start (fun e => h.before (e ▸ hi)),
      F.interval_limit hu h ((F.B_left _).trans (F.mem_block.mp hi))⟩
  exact fun e => h.run _ e.1 e.2

theorem closing (hu : U.card = d+1) (h : Stretch (F.block U) a b) :
    ∃ t, F.Gate U t a b := by
  obtain ⟨t,e,g⟩ := F.gate hu (show F.boundary U a from Or.inr ⟨(h.ends F.size).1,h.before⟩)
  have hle := F.interval_limit hu h (g.right.trans (erase_subset _ _))
  have hp := past_start g.diff.symm
  have hm := h.run _ hp hle
  have eq : e = b := by
    suffices hs : e-a = b-a from sub_left_inj.mp hs
    apply Fin.ext
    by_contra hn
    have hne : (e+1-a).val = (e-a).val + 1 := by
      rw [show e+1-a = e-a+1 by abel,Fin.val_add,Fin.val_one',
        Nat.mod_eq_of_lt (show 1 < n by have := F.size;omega),Nat.mod_eq_of_lt (by omega)]
    have hm' := h.run (e+1) (by omega) (by omega)
    exact (cyclic_step F.size e).1 (F.contact_unique g.swap hm hm' (Or.inl rfl) (Or.inr rfl))
  exact ⟨t,eq ▸ g⟩

end Joint

end RankCompetition.NR01.Odd.Cubic
