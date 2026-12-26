module

public import Specialization.Options

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule Variations.Route BudgetAsymptotics.Circuit

variable {K : Type} [Field K] [CharZero K] {O : ValuationSubring K} {V : Space K}
  {D : Finset ℕ} {v : ℕ → K[X]} {i n b : ℕ} {P : Route K}

def Record (P : Route K) (i : ℕ) (O : ValuationSubring K) (D : Finset ℕ) :=
  ∃ v, Table O (P.V i) D v ∧ StableRows (P.freeze ⊤ i) D v

lemma Record.card (record : Record P i O D) (valid : P.Valid b n) (hi : i ≤ n) :
    D.card = i+2 := by
  obtain ⟨_,table,_⟩ := record
  exact table.dim.symm.trans (history_dim (valid.history hi))

lemma operations (valid : P.Valid b n) (hi : i < n) (h : Table O (P.V i) D v)
    (stable : StableRows (P.freeze ⊤ i) D v) {x y : D}
    (first : Leading O (coordinates D (P.f i)) x)
    (second : Leading O (coordinates D (P.g i)) y) :
    ∃ E, D ⊆ E ∧ Record P (i+1) O E ∧ x.val+y.val ∈ E := by
  have gate := valid.gate _ hi
  have now : Still (P.freeze ⊤ (i+1)) (P.product i) :=
    fun _ hd => P.product_fixed hd (Nat.lt_succ_self _)
  obtain ⟨E,w,sub,tab,fix⟩ := h.enlarge
    (stable.weaken (P.freeze_le ⊤ (Nat.le_succ i))) gate.fresh now
  rw [←gate.next] at tab
  refine ⟨E,sub,⟨w,tab,fix⟩,?_⟩
  have u := h.normalized gate.left first
  have v' := h.normalized gate.right second
  apply tab.degree_mem _ (u.mul v')
  rw [normalize,normalize,smul_mul_assoc,mul_smul_comm]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  rw [gate.next]
  exact new_mem _ _

theorem second_options (valid : P.Valid b n) (hi : i < n) (h : Table O (P.V i) D v)
    (stable : StableRows (P.freeze ⊤ i) D v) {x : D}
    (first : Leading O (coordinates D (P.f i)) x) :
    ∃ G ⊆ D, G.Nonempty ∧ finrank K (P.second ⊤ i) ≤ G.card ∧
      ∀ y ∈ G, ∃ B E, D ⊆ E ∧ Record P (i+1) B E ∧ x.val+y ∈ E := by
  have gate := valid.gate _ hi
  have nz : P.g i ≠ 0 := fun hz => gate.fresh (by rw [product,hz,mul_zero];exact Submodule.zero_mem _)
  let S := P.half ⊤ i
  refine ⟨options O S D (P.g i),options_sub,options_nonempty h gate.right nz S,
    options_rank h (valid.second_le hi ⊤),?_⟩
  intro y hy
  obtain ⟨mem,B,ext,lead⟩ := options_mem.mp hy
  have above : Above O S B := ext
  have old := above.table h (stable.weaken inf_le_left)
  have still : Still S (P.f i) := fun _ hd => hd.2
  have raised := above.leading (x := coordinates D (P.f i)) (fun j : D => still.coeff j.val) first
  exact ⟨B,operations valid hi old stable raised lead⟩

end
end MultiplicationBudget.Specialization
