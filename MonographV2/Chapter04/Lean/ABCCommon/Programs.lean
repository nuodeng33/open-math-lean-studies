module

public import ABCCommon.History

/-! Projection to the original Computes predicate and simultaneous readouts via the same padded computation. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma extend_grow (h : Grow n V) (r : Computes V m p) :
    ∃ W, Grow (n+m) W ∧ V ≤ W ∧ p ∈ W := by
  induction r generalizing n with
  | finish hp => exact ⟨_,h,le_rfl,hp⟩
  | @gate V m p f g hf hg _ ih =>
    obtain ⟨W,run,le,hp⟩ := ih (h.step hf hg)
    rw [Nat.add_right_comm,add_assoc] at run
    exact ⟨_,run,le_trans le_sup_left le,hp⟩

theorem computes_iff : Computes (inputs ℝ) n p ↔ ∃ V, Grow n V ∧ p ∈ V := by
  constructor
  · intro h
    obtain ⟨V,hV,_,hp⟩ := extend_grow Grow.start h
    exact ⟨V,by simpa using hV,hp⟩
  rintro ⟨V,hV,hp⟩
  exact hV.computes hp

lemma Grow.pad (h : Grow n V) (le : n ≤ m) : Grow m V := by
  induction le with
  | refl => exact h
  | step _ ih =>
    have e : addRow V (0*0) = V :=
      le_antisymm (extendRow (by rw [mul_zero];exact V.zero_mem) le_rfl) le_sup_left
    exact e ▸ ih.step V.zero_mem V.zero_mem

theorem pair_iff :
    Pair M D ↔ ∃ n ≤ 5, ∃ V, Grow n V ∧ M ∈ V ∧ D ∈ V := by
  constructor
  · exact fun hp => ⟨5,le_rfl,hp⟩
  rintro ⟨_,le,_,h,hM,hD⟩
  exact ⟨_,h.pad le,hM,hD⟩

lemma Pair.projections (h : Pair M D) :
    Computes (inputs ℝ) 5 M ∧ Computes (inputs ℝ) 5 D := by
  obtain ⟨V,run,hm,hd⟩ := h
  exact ⟨run.computes hm,run.computes hd⟩

theorem Pair.sixth (h : Pair M D) :
    ∃ V, Grow 5 V ∧ M ∈ V ∧ D ∈ V ∧ ∀ f ∈ V, ∀ g ∈ V, ∀ w ∈ V,
      Computes (inputs ℝ) 6 (f*g+w) := by
  obtain ⟨V,run,hm,hd⟩ := h
  exact ⟨V,run,hm,hd,fun f hf g hg w hw =>
    (run.step hf hg).computes ((addRow V _).add_mem (newRow _ _) (oldRow hw))⟩

end
end MultiplicationBudget.ABCCommon
