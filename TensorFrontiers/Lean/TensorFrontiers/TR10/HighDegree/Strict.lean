module

public import TensorFrontiers.TR10.HighDegree.Count

/-! The unconditional range of ranks strictly less than the order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

variable {T : Tensor d n}

theorem minimal_exists (F : Frame T r) (ht : T ≠ 0) :
    ∃ x I, Minimal F.m x I := by
  obtain ⟨w, hw⟩ := Binding.nonzero_word ht
  have hne : F.m (basisWord w) ≠ 0 := by
    intro he
    have hv := F.eval (basisWord w)
    rw [he, dotProduct_zero, ev_basis] at hv
    exact hw hv.symm
  let R := (Finset.range (r+1)).filter fun j =>
    ∃ x, F.m x ≠ 0 ∧ finrank ℂ (dirs F.m x univ) = j
  have hR (x : Config d n) (h : F.m x ≠ 0) : finrank ℂ (dirs F.m x univ) ∈ R :=
    mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (dirs_rank _ _ _)), x, h, rfl⟩
  obtain ⟨j, hj, hmax⟩ := R.exists_max_image id ⟨_, hR _ hne⟩
  obtain ⟨x, hx, he⟩ := (mem_filter.mp hj).2
  have hl : Large F.m x univ := by
    refine ⟨hx, ?_⟩
    rw [he]
    exact fun y hy => hmax _ (hR y hy)
  let L := univ.filter fun I : Finset (Fin d) => ∃ y, Large F.m y I
  have hn : L.Nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _, x, hl⟩⟩
  obtain ⟨I, hi, hmin⟩ := L.exists_min_image Finset.card hn
  obtain ⟨y, hy⟩ := (mem_filter.mp hi).2
  refine ⟨y, I, hy, ?_⟩
  intro i hi z hz
  have hlt := hmin (I.erase i) (mem_filter.mpr ⟨mem_univ _, z, hz⟩)
  exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem hi)) hlt

theorem Frame.symBorder_of_room (F : Frame T r) (hd : 3 ≤ d) (hs : Symmetric T)
    (hr : Room F.m) : SymBorder T r := by
  by_cases hT : T = 0
  · rw [hT]
    exact Binding.zero_symBorder _ _ _
  obtain ⟨x, I, hm⟩ := minimal_exists F hT
  have hpos := hr.spare hd (packet_cont F.E) hm
  obtain ⟨h, hh⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hpos)
  exact (system_exists F).some.room_transfer hd hs hr hm hh

/-- Formats with ordinary border rank strictly below the order. -/
theorem strict_range (hd : 3 ≤ d) (hs : Symmetric T) (hr : r < d)
    (hb : Border T r) : SymBorder T r := by
  induction r with
  | zero => exact Binding.symBorder_zero hb
  | succ r ih =>
    rcases border_chart (by omega) hb with h|⟨c, hc⟩
    · exact (ih (by omega) h).succ
    obtain ⟨F⟩ := frame_of_chart hc
    exact F.symBorder_of_room hd hs (.inl fun x _ =>
      (dirs_rank F.m x univ).trans (by omega))

end TensorFrontiers.TR10.HighDegree
