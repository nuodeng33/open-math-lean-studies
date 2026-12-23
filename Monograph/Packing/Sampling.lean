module

public import Packing.Distribution

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

variable {A : Finset ℕ} {g s B u H : ℕ} {f : ℕ → Finset ℕ}

def maximum (f : ℕ → Finset ℕ) (j : ℕ) := (f j).sup id

namespace Groups

variable (h : Groups A B g s u f)

include h in
lemma peak_mem (hg : 0 < g) (hs : 0 < s) {j : ℕ} (hj : j ≤ u) :
    maximum f j ∈ f j := by
  have pos : 0 < (f j).card := by
    cases j with
    | zero => rw [h.first];exact hg
    | succ j => rw [h.rest _ hj];exact hs
  obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup _ (Finset.card_pos.mp pos) id
  unfold maximum
  rw [eq]
  exact hi

include h in
lemma low_step (hg : 0 < g) (hs : 0 < s) {j : ℕ} (hj : j ≤ u) :
    maximum f 0 ≤ maximum f j := by
  by_cases eq : j=0
  · rw [eq]
  have next := h.distinct 0 j (Nat.pos_of_ne_zero eq) hj _
    (h.peak_mem hg hs (Nat.zero_le _)) _ (h.peak_mem hg hs hj)
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^B)).trans next.le

def low (h : Groups A B g s u f) (i : Fin g) :=
  (f 0).orderEmbOfFin h.first i

def high (h : Groups A B g s u f) (j : ℕ) (i : Fin s) :=
  if hj : j < u then (f (j+1)).orderEmbOfFin (h.rest j hj) i else 0

lemma low_mem (i : Fin g) : h.low i ∈ f 0 := Finset.orderEmbOfFin_mem ..

lemma high_mem {j : ℕ} (hj : j < u) (i : Fin s) : h.high j i ∈ f (j+1) := by
  rw [high,dite_eq_left hj]
  exact Finset.orderEmbOfFin_mem ..

lemma increasing {j k : Fin u} (lt : j < k) (x y : Fin s) :
    h.high j.val x < h.high k.val y := by
  have le := h.distinct (j.val+1) (k.val+1) (by omega) k.isLt _
    (h.high_mem j.isLt x) _ (h.high_mem k.isLt y)
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^B)).trans_lt le

lemma low_inj : Function.Injective h.low := ((f 0).orderEmbOfFin h.first).injective

lemma high_inj : Function.Injective (fun p : Fin u × Fin s => h.high p.1.val p.2) := by
  rintro ⟨j,x⟩ ⟨k,y⟩ eq
  change h.high j.val x = h.high k.val y at eq
  rcases lt_trichotomy j k with lt|rfl|gt
  · exact ((h.increasing lt x y).ne eq).elim
  · rw [high,high,dite_eq_left j.isLt,dite_eq_left j.isLt] at eq
    exact Prod.ext rfl (((f _).orderEmbOfFin _).injective eq)
  exact ((h.increasing gt y x).ne eq.symm).elim

lemma draws (p : Label u (Fin g) (Fin s)) : trial u h.low h.high p ∈ A := by
  unfold trial
  split
  · exact h.sub _ p.1.1.isLt (h.high_mem p.1.1.isLt _)
  exact h.sub 0 (Nat.zero_le _) (h.low_mem _)

end Groups

end
end MultiplicationBudget.Packing
