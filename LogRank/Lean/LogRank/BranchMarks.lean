module

public import LogRank.CornerCriterion

/-! A disjoint protocol produces a binary factorization.
The entrywise incidence vectors will give short codes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {E : Pieces (colorMatrix f b) n}

def Binary (E : Pieces F n) :=
  (∀ i x, E.L i x = 0 ∨ E.L i x = 1) ∧ ∀ i y, E.R i y = 0 ∨ E.R i y = 1

def marks (E : Pieces F n) (x : X) (y : Y) (i : Fin n) := E.L i x * E.R i y

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem from_protocol (hc : Computes f d) (b : Bool) :
    ∃ E : Pieces (colorMatrix f b) (2^d), Binary E := by
  obtain ⟨P,rfl,hp⟩ := hc
  obtain ⟨U,V,he⟩ := Literals.units P b hp
  have hb (v) : Literals.bit v ∈ Set.Icc (0:ℝ) 1 := by cases v <;> simp [Literals.bit]
  refine ⟨⟨fun j x => Literals.bit (U x j),fun j y => Literals.bit (V y j),
    fun _ _ => hb _, fun _ _ => hb _, he⟩,?_,?_⟩
  · intro i x
    change Literals.bit (U x i) = 0 ∨ Literals.bit (U x i) = 1
    cases U x i <;> simp [Literals.bit]
  · intro i y
    change Literals.bit (V y i) = 0 ∨ Literals.bit (V y i) = 1
    cases V y i <;> simp [Literals.bit]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem positive_mark (E : Pieces F n) (x y i) : 0 ≤ marks E x y i :=
  mul_nonneg (E.left i x).1 (E.right i y).1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem mark_on (h : f x y = b) (E : Pieces (colorMatrix f b) n) :
    ∑ i, marks E x y i = 1 := (E.sum x y).symm.trans (by simp [h])

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem mark_off (h : f x y ≠ b) (E : Pieces (colorMatrix f b) n) :
    marks E x y = 0 := by
  have hh : ∑ i, marks E x y i = 0 := (E.sum x y).symm.trans (by simp [h])
  exact funext fun i => (sum_eq_zero_iff_of_nonneg
    (fun j _ => positive_mark E x y j)).mp hh i (mem_univ _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem marked (he : Binary E) (x y i) : marks E x y i = 0 ∨ marks E x y i = 1 := by
  rcases he.1 i x with h|h <;> simp [marks,h,he.2 i y]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem code (he : Binary E) (hn : 0 < n) :
    ∃ c : X → Y → Fin n, ∀ x y, f x y = b → ∀ j, marks E x y j = if c x y = j then 1 else 0 := by
  suffices ∀ x y, ∃ i : Fin n, f x y = b → ∀ j, marks E x y j = if i = j then 1 else 0 by
    choose c hc using this
    exact ⟨c,hc⟩
  intro x y
  by_cases hx : f x y = b
  · obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ((mark_on hx E).trans_ne one_ne_zero)
    have ht := (marked he x y i).resolve_left hi
    refine ⟨i,fun _ j => ?_⟩
    by_cases hj : i = j
    · rw [← hj,ite_eq_left rfl,ht]
    rw [ite_eq_right hj]
    have hh := add_sum_erase univ (marks E x y) (mem_univ i)
    rw [mark_on hx,ht] at hh
    have hz : ∑ j ∈ univ.erase i, marks E x y j = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg (fun k _ => positive_mark E x y k)).mp hz j
      (mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩)
  exact ⟨⟨0,hn⟩,fun h => (hx h).elim⟩

end LogRank.Corners
