module

public import LogRank.DualBandLower

/-! With a single strategy, the midpoint line is optimal even on a larger table with only a projected full cube. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DualBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure RealMenu StructureCompetition
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

open Module
variable [Fintype X]

theorem single {U : Submodule ℝ (X → ℝ)} (hu : finrank ℝ U < Fintype.card X) :
    ∃ w, Fails U w (1/2) := by
  obtain ⟨x,hx⟩ := normal hu (show (0:ℝ) < 2 by norm_num)
  let w : X → Bool := fun i => decide (0 ≤ x i)
  let v : X → Bool := fun i => !(w i)
  have he : val w x - val v x = 2 := by
    rw [val,val,← sum_sub_distrib,← hx.1]
    apply sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ x i
    · simp [v,w,hi,abs_of_nonneg hi]
    simp [v,w,hi,abs_of_neg (lt_of_not_ge hi)]
  rcases le_total 1 (val w x) with hw|hw
  · exact ⟨w,hx.fails (by norm_num) (hw.trans (le_abs_self _))⟩
  exact ⟨v,hx.fails (by norm_num) ((show 1 ≤ -val v x by linarith).trans (neg_le_abs _))⟩

variable [Fintype Y] [Fintype I] {p : I → Y}

theorem Complete.one (h : Complete f p) (hd : d < Fintype.card I) (hd' : 0 < d) :
    freeMenuError f d 1 = 1/2 := by
  apply le_antisymm (midpoint f hd' (by decide))
  apply le_csInf (W_set_nonempty (freeStrategy Y d) (targets f) (by decide : 0 < 1))
  rintro _ ⟨T,hT,ht,rfl⟩
  obtain ⟨a,ha⟩ := (show T.Nonempty from hT)
  have dim : finrank ℝ (a.val.map (project p)) ≤ d :=
    (Submodule.finrank_map_le _ _).trans a.property
  obtain ⟨w,hw⟩ := single (dim.trans_lt hd)
  obtain ⟨x,hx⟩ := h w
  have eq (i : I) : (bitMatrix f).row x (p i) = bit w i := by simp [bit,hx]
  apply le_trans _ (menuPointErr_le_menuErr _ (targets_compact f) T hT (row_target f x))
  apply le_inf'
  intro i hi
  rw [card_le_one.mp ht i hi a ha]
  exact restrict_lower _ eq hw

end LogRank.DualBand
