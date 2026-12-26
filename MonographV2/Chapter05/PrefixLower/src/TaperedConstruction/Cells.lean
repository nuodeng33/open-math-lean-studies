module

public import TaperedConstruction.Subtraction

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

/-- Each chain gets one actual and one free side at the last product. -/
def cell {ι : Type*} (w L C : ℕ) (F G : ℕ → Formal ι) (l : ℕ) :=
  ∑ j ∈ Finset.range C,
    corrected ε (fixed (X^(j*w))) (fixed (X^(j*w+L))) (F (l*C+j)) (G (l*C+j))

def packed {ι : Type*} (w L M C : ℕ) (F G : ℕ → Formal ι) :=
  block (C*w) M (cell w L C F G)

variable {ι : Type*} {r w L M C d k : ℕ} {V W : Bank ι} {F G : ℕ → Formal ι}

theorem cell_origin (l : ℕ) :
    origin (cell w L C F G l) = block w C (fun j =>
      origin (F (l*C+j)) + X^L * origin (G (l*C+j))) := by
  rw [cell,origin_sum,block]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [corrected_origin,pow_add,mul_add,mul_assoc]

theorem cell_variation (l : ℕ) (i : ι) :
    variation i (cell w L C F G l) = block w C (fun j =>
      variation i (F (l*C+j)) + X^L * variation i (G (l*C+j))) := by
  rw [cell,variation_sum,block]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [corrected_variation,pow_add,mul_add,mul_assoc]

theorem packed_origin :
    origin (packed w L M C F G) =
      block w (M*C) (fun j => origin (F j) + X^L * origin (G j)) := by
  simp only [packed,origin_block,cell_origin]
  exact block_flat w M C (fun j => origin (F j) + X^L * origin (G j))

theorem packed_variation (i : ι) :
    variation i (packed w L M C F G) =
      block w (M*C) (fun j => variation i (F j) + X^L * variation i (G j)) := by
  simp only [packed,variation_block,cell_variation]
  exact block_flat w M C (fun j => variation i (F j) + X^L * variation i (G j))

structure Offsets (V : Bank ι) (C w L : ℕ) : Prop where
  fst : ∀ j < C, X^(j*w) ∈ V
  snd : ∀ j < C, X^(j*w+L) ∈ V
  prod : ∀ j < C, X^(j*w+(j*w+L)) ∈ V
  stride : X^(C*w) ∈ V

theorem Offsets.transport (h : Offsets V C w L) (inc : V ≤ W) : Offsets W C w L :=
  ⟨fun j hj => inc (h.fst j hj),fun j hj => inc (h.snd j hj),
    fun j hj => inc (h.prod j hj), inc h.stride⟩

lemma position_le {j : ℕ} (h : j < C) (hl : L ≤ w) : j*w+L ≤ C*w := by
  exact (Nat.add_le_add_left hl (j*w)).trans
    ((Nat.succ_mul j w).symm.le.trans (Nat.mul_le_mul_right w h))

theorem Base.offsets (h : Base V) (hr : r ≤ 2^k) (hl : L ≤ w) (hw : C*w+C*w ≤ r) :
    ∃ W, Build r V (C*(9*k)+3*k) W ∧ Offsets W C w L := by
  have pl (j : ℕ) (hj : j < C) := position_le hj hl
  obtain ⟨U,hu,h₁⟩ := h.batch hr (n := C) (fun j => j*w)
    (fun j hj => by have := pl j hj; omega)
  obtain ⟨Z,hz,h₂⟩ := (h.transport hu.include).batch hr (n := C) (fun j => j*w+L)
    (fun j hj => by have := pl j hj; omega)
  obtain ⟨T,ht,h₃⟩ := (h.transport (hu.include.trans hz.include)).batch hr
    (n := C) (fun j => j*w+(j*w+L)) (fun j hj => by have := pl j hj; omega)
  obtain ⟨W,hW,h₄⟩ := (h.transport ((hu.include.trans hz.include).trans ht.include)).power
    (show C*w ≤ r by omega) hr
  refine ⟨W,.merge ((hu.then_do hz).then_do ht) hW (by nlinarith),?_,?_,?_,h₄⟩
  · exact fun j hj => hW.include (ht.include (hz.include (h₁ j hj)))
  · exact fun j hj => hW.include (ht.include (h₂ j hj))
  · exact fun j hj => hW.include (h₃ j hj)

end
end MultiplicationBudget.TaperedConstruction
