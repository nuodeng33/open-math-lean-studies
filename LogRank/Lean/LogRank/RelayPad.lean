module

public import LogRank.RelayPolynomial

/-! A rank-preserving completion on a full binary group by occupying the unit vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


open Spread
variable {f : X → Y → Bool} {z : Word Y}

def unit (y : Y) : Word Y := fun x => if x=y then 1 else 0

theorem injective : Function.Injective (unit (Y := Y)) := by
  intro x y he
  have h := congrFun he x
  by_contra hn
  simp [unit,hn] at h

def occupied (z : Word Y) := ∃ i, unit i = z

def pad (f : X → Y → Bool) (x : X) (z : Word Y) :=
  if h : occupied z then f x h.choose else false

theorem inside (f : X → Y → Bool) (x : X) (i : Y) : pad f x (unit i) = f x i := by
  have h : occupied (unit i) := ⟨i,rfl⟩
  unfold pad
  rw [dite_eq_left_of_eq_true (eq_true h),injective h.choose_spec]

theorem outside (f : X → Y → Bool) (x : X) (h : ¬ occupied z) : pad f x z = false := by
  simp [pad,h]

theorem pad_rank [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    (commMatrix (pad f)).rank = (commMatrix f).rank := by
  rw [← Matrix.finrank_span_range_col,← Matrix.finrank_span_range_col]
  apply congrArg (fun V : Submodule ℝ (X → ℝ) => Module.finrank ℝ V)
  have he (i : Y) : (commMatrix (pad f)).col (unit i) = (commMatrix f).col i := by
    funext x
    simp only [col_apply,commMatrix,inside]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    by_cases hw : occupied w
    · obtain ⟨i,rfl⟩ := hw
      rw [he]
      exact Submodule.subset_span (Set.mem_range_self _)
    have hh : (commMatrix (pad f)).col w = 0 := by
      funext x
      simp [commMatrix,outside _ _ hw,Matrix.col]
    rw [hh]
    exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [← he]
  exact Submodule.subset_span (Set.mem_range_self _)

end LogRank.Relay
