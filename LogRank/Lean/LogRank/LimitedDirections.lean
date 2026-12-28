module

public import LogRank.DirectedPacking

/-! All but few incident vertices have many low-cost alternatives.
No triangle inequality or symmetric relation is required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

def Limited (P : I → Prop) (R : I → I → Prop) (k : ℕ) :=
  ∀ S : Finset I, (∀ i ∈ S, P i) → (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R i j) → S.card ≤ k

variable {A : I → Prop} {R : I → I → Prop}

theorem code_limited (c : I → Fin k)
    (hh : ∀ i j, A i → A j → c i = c j → R i j) :
    Limited A R k := by
  intro S hs he
  have hi : Set.InjOn c S := by
    intro i h₁ j h₂ h
    by_contra hn
    exact he _ h₁ _ h₂ hn (hh _ _ (hs _ h₁) (hs _ h₂) h)
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

variable [Fintype I] [DecidablePred A]

theorem few_exceptions (hl : Limited A R k) (m : ℕ) (U : I → Finset I)
    (hu : ∀ i j, A j → R i j → j ∈ U i) :
    ∑ i, (if A i ∧ (U i).card < m then 1 else 0 : ℕ) ≤ k*(2*m) := by
  rw [← card_filter]
  let S := univ.filter (fun i => A i ∧ (U i).card < m)
  have ha (i) (hi : i ∈ S) : A i := (mem_filter.mp hi).2.1
  have hc (i) (hi : i ∈ S) : (around S R i).card < m := by
    apply lt_of_le_of_lt _ (mem_filter.mp hi).2.2
    apply card_le_card
    intro j hj
    exact hu i j (ha _ (mem_filter.mp hj).1) (mem_filter.mp hj).2
  by_contra! hn
  obtain ⟨U,hu,hh,hr⟩ := select_both _ k S hc hn
  exact hh.not_ge (hl _ (fun i hi => ha _ (hu hi)) hr)

structure Sparse (f : X → Y → Bool) (b : Bool) (T : Potential X Y) (z : ℝ) (k : ℕ) : Prop where
  rows : ∀ y, Limited (fun x => f x y = b) (fun x x' => rowGap T z x x' y ≤ z/4) k
  cols : ∀ x, Limited (fun y => f x y = b) (fun y y' => colGap T z x y y' ≤ z/4) k

def cost (f : X → Y → Bool) (b : Bool) (T : Potential X Y) (z : ℝ) (m : ℕ)
    (x : X) (y : Y) :=
  (if f x y = b ∧ (rowSet f b T z x y).card < m then 1 else 0 : ℕ) +
  (if f x y = b ∧ (colSet f b T z x y).card < m then 1 else 0 : ℕ)

theorem Sparse.total (h : Sparse f b T z k) (m : ℕ) :
    ∑ x, ∑ y, cost f b T z m x y ≤
      Fintype.card Y*(k*(2*m)) + Fintype.card X*(k*(2*m)) := by
  simp only [cost,sum_add_distrib]
  rw [sum_comm]
  apply Nat.add_le_add
  · have hh (y : Y) (_hy : y ∈ (univ : Finset Y)) := few_exceptions (h.rows y) m
      (fun x => rowSet f b T z x y) (fun _ _ ha he => mem_filter.mpr ⟨mem_univ _,ha,he⟩)
    simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum hh
  · have hh (x : X) (_hx : x ∈ (univ : Finset X)) := few_exceptions (h.cols x) m
      (colSet f b T z x) (fun _ _ ha he => mem_filter.mpr ⟨mem_univ _,ha,he⟩)
    simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum hh

end LogRank.Corners
