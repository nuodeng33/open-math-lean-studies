module

public import LogRank.MailCore
public import StructureCompetition.FiniteCover

/-! An encoder is fixed across the rows assigned to it. Each row may
choose any real decoder. Distances on the actual zero-one rows use the sup norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mail

open Finset StructureCompetition LogRankConjecture
open scoped Classical
variable {X Y : Type} {a b j n r : ℕ} {f : X → Y → Bool}

abbrev Encoder (Y : Type) (b : ℕ) := Y → Fin (2^b)

/-- All real-valued decodings of one fixed reply encoder. -/
def answers (Y : Type) (b : ℕ) (e : Encoder Y b) : Set (Y → ℝ) :=
  Set.range (fun d : Fin (2^b) → ℝ => d ∘ e)

/-- The actual rows of the input. No additional target is included. -/
def rows (f : X → Y → Bool) : Set (Y → ℝ) := Set.range (bitMatrix f).row

theorem answers_nonempty (Y : Type) (b : ℕ) (e : Encoder Y b) : (answers Y b e).Nonempty :=
  ⟨_,(fun _ => 0),rfl⟩

theorem rows_nonempty [Nonempty X] (f : X → Y → Bool) : (rows f).Nonempty :=
  Set.range_nonempty _

theorem rows_compact [Finite X] [Fintype Y] (f : X → Y → Bool) : IsCompact (rows f) :=
  (Set.finite_range _).isCompact

variable [Fintype Y]

theorem answers_hit (e : Encoder Y b) (x : X)
    (h : ∃ d : Fin (2^b) → Bool, ∀ y, d (e y) = f x y) :
    strategyErr (answers Y b) e ((bitMatrix f).row x) = 0 := by
  obtain ⟨d,hd⟩ := h
  rw [strategyErr_eq_infDist_S]
  apply Metric.infDist_zero_of_mem
  refine ⟨fun i => if d i then 1 else 0,?_⟩
  funext y
  simp only [Function.comp_apply,hd,Matrix.row_apply,bitMatrix_apply]

/-- Rounding applies to a decoder below the strict half threshold.
The real infimum need not be attained to make the argument work. -/
theorem answers_round (e : Encoder Y b) (x : X)
    (h : strategyErr (answers Y b) e ((bitMatrix f).row x) < 1/2) :
    ∃ d : Fin (2^b) → Bool, ∀ y, d (e y) = f x y := by
  rw [strategyErr_eq_infDist_S,Metric.infDist_lt_iff (answers_nonempty Y b e)] at h
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := h
  refine ⟨fun i => decide (1/2 < v i), fun y => ?_⟩
  have hd := (dist_le_pi_dist ((bitMatrix f).row x) (v ∘ e) y).trans_lt hv
  rw [Real.dist_eq,Matrix.row_apply,bitMatrix_apply,Function.comp_apply] at hd
  obtain ⟨hl,hu⟩ := abs_lt.mp hd
  cases hx : f x y <;> simp [hx] at hl hu ⊢ <;> linarith

theorem answers_half (e : Encoder Y b) (f : X → Y → Bool) (x : X) :
    strategyErr (answers Y b) e ((bitMatrix f).row x) ≤ 1/2 := by
  have ht : (fun _ => (1:ℝ)/2) ∈ answers Y b e := ⟨fun _ => 1/2,rfl⟩
  rw [strategyErr_eq_infDist_S]
  apply (Metric.infDist_le_dist_of_mem ht).trans
  rw [dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1/2)]
  intro y
  cases hx : f x y <;> norm_num [Matrix.row_apply,bitMatrix_apply,Real.dist_eq,hx]

theorem answers_value (e : Encoder Y b) (f : X → Y → Bool) (x : X) :
    strategyErr (answers Y b) e ((bitMatrix f).row x) =
      if ∃ d : Fin (2^b) → Bool, ∀ y, d (e y) = f x y then 0 else 1/2 := by
  split
  · exact answers_hit _ _ ‹_›
  next h => exact le_antisymm (answers_half _ _ _) (le_of_not_gt fun ht => h (answers_round _ _ ht))

end LogRank.Mail
