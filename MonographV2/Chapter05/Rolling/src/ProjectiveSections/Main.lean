module

public import ProjectiveSections.Original

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open Module Polynomial IsLocalRing

variable {K : Type} [Field K] [CharZero K] {O : ValuationSubring K}
  {P : Route K} {n b i : ℕ} {v : ℕ → K[X]} {D : Finset ℕ}

def State (P : Route K) (i : ℕ) (D : Finset ℕ) :=
  ∃ O : ValuationSubring K, Rational O ∧ Record P i O D

lemma State.reached (h : State P i D) : Reached P i D := by
  obtain ⟨B,_,e⟩ := h
  exact ⟨B,e⟩

lemma rational_top (K : Type) [Field K] [CharZero K] : Rational (⊤ : ValuationSubring K) := by
  intro n h
  rw [ValuationSubring.mem_nonunits_iff_or]
  exact not_or.mpr ⟨by positivity,fun bad => bad trivial⟩

theorem state_start (valid : P.Valid b n) (hi : i ≤ n) : State P i (P.old i) := by
  obtain ⟨A,w,t⟩ := exists_table ⊤ (history_bound (valid.history hi)).finite
  rw [pivot_unique (valid.pivots hi) t.top_pivots]
  refine ⟨⊤,rational_top K,w,t,?_⟩
  intro x hx d hd
  apply t.known (valid.preserve hi hd (t.inside _ hx))
  intro y hy
  rw [coeff_vary,t.row _ hx _ hy]
  split <;> simp

/-- A generic pair of normalized input lines at the current
projective prefix, with its actual new recorded pivot set. -/
theorem ordinary_pair (valid : P.Valid b n) (hi : i < n)
    (rational : Rational O) (tab : Table O (P.V i) D v)
    (still : StableRows (P.freeze ⊤ i) D v) :
    ∃ (B : ValuationSubring K) (e : Above O (P.freeze ⊤ i) B) (rat : Rational B),
      let _ := rat.characteristic
      ∃ (s t : D) (a : Leading B (coordinates D (P.f i)) s)
        (b' : Leading B (coordinates D (P.g i)) t) (E : Finset ℕ),
        D ⊆ E ∧ s.val+t.val ∈ E ∧ Record P (i+1) B E ∧
        2*D.card ≤ P.loss ⊤ i + joint (relative e) (reduction a) (reduction b') + 2 := by
  have gate := valid.gate i hi
  have left : P.f i ≠ 0 := fun e => gate.fresh (by rw [Route.product,e,zero_mul];exact zero_mem _)
  have right : P.g i ≠ 0 := fun e => gate.fresh (by rw [Route.product,e,mul_zero];exact zero_mem _)
  obtain ⟨B,e,rat,s,t,a,b',bound⟩ := pair_survival rational (P.freeze ⊤ i)
    (original_nonzero tab gate.left left) (original_nonzero tab gate.right right)
  have := rat.characteristic
  obtain ⟨E,sub,next,hit⟩ := operations valid hi (e.table tab still) still a b'
  refine ⟨B,e,rat,s,t,a,b',E,sub,hit,next,?_⟩
  have he := original_rank valid hi tab
  omega

theorem State.next (h : State P i D) (valid : P.Valid b n) (hi : i < n) :
    ∃ E, D ⊆ E ∧ State P (i+1) E := by
  obtain ⟨_,rat,v,tab,still⟩ := h
  obtain ⟨B,_,rational,_,_,_,_,E,sub,_,next,_⟩ := ordinary_pair valid hi rat tab still
  exact ⟨E,sub,B,rational,next⟩

end
end MultiplicationBudget.ProjectiveSections
