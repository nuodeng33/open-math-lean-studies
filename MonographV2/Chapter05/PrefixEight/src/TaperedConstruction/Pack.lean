module

public import TaperedConstruction.Cells

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

variable {ι : Type*} {r w L M C d k : ℕ} {V W : Bank ι} {F G : ℕ → Formal ι}

theorem Offsets.cell (h : Offsets V C w L) (hl : L ≤ w) (hw : C*w ≤ d) (hr : d+d ≤ r)
    (l : ℕ) (hf : ∀ j < C, Usable V d (F (l*C+j)))
    (hg : ∀ j < C, Usable V d (G (l*C+j))) :
    ∃ W, Build r V C W ∧ Usable W (d+d) (TaperedConstruction.cell w L C F G l) := by
  let y := fun j => corrected ε (fixed (X^(j*w))) (fixed (X^(j*w+L))) (F (l*C+j)) (G (l*C+j))
  have bounds (j : ℕ) (hj : j < C) := corrected_degrees
    (A := (fixed (X^(j*w)) : Formal ι)) (B := fixed (X^(j*w+L)))
    (by rw [fixed_power,natDegree_X_pow]; have := position_le hj hl; omega)
    (by rw [fixed_power,natDegree_X_pow]; exact (position_le hj hl).trans hw)
    (hf j hj).degree (hg j hj).degree
  have make (j : ℕ) (hj : j < C) (U : Bank ι) (inc : V ≤ U) :
      ∃ W, Build r U 1 W ∧ y j ∈ W := by
    refine ⟨_,.step (A := fixed (X^(j*w))) (D := fixed (X^(j*w+L)))
      ?_ ?_ ?_ (inc (hf j hj).mem) (inc (hg j hj).mem) ((bounds j hj).1.trans hr), new_mem _ _⟩
    · rw [fixed_power]; exact inc (h.fst j hj)
    · rw [fixed_power]; exact inc (h.snd j hj)
    · rw [fixed_power,fixed_power,←pow_add]; exact inc (h.prod j hj)
  obtain ⟨W,hW,hY⟩ := assemble y make
  rw [Nat.mul_one] at hW
  exact ⟨W,hW,Usable.sum (fun j hj => ⟨hY j (Finset.mem_range.mp hj),
    (bounds j (Finset.mem_range.mp hj)).2⟩)⟩

theorem Base.packed (h : Base V) (hr : r ≤ 2^k) (hl : L ≤ w) (hw : C*w ≤ d)
    (hd : M*(C*w)+(d+d) ≤ r)
    (hf : ∀ j < M*C, Usable V d (F j)) (hg : ∀ j < M*C, Usable V d (G j)) :
    ∃ W, Build r V (C*(9*k)+3*k + M*C + M) W ∧
      Usable W (M*(C*w)+(d+d)) (TaperedConstruction.packed w L M C F G) := by
  obtain ⟨U,hu,off⟩ := h.offsets hr hl (show C*w+C*w ≤ r by omega)
  have make (l : ℕ) (hlt : l < M) (W : Bank ι) (le : U ≤ W) :
      ∃ Z, Build r W C Z ∧ cell w L C F G l ∈ Z := by
    have small (j : ℕ) (hj : j < C) : l*C+j < M*C := by
      have hh := Nat.mul_le_mul_right C hlt
      rw [Nat.succ_mul] at hh
      omega
    obtain ⟨Z,hz,hc⟩ := (off.transport le).cell hl hw (show d+d ≤ r by omega) l
      (fun j hj => (hf _ (small j hj)).transport (hu.include.trans le))
      (fun j hj => (hg _ (small j hj)).transport (hu.include.trans le))
    exact ⟨Z,hz,hc.mem⟩
  obtain ⟨W,hw',hW⟩ := assemble _ make
  have small (l : ℕ) (hlt : l < M) : Usable W (d+d) (cell w L C F G l) := by
    refine ⟨hW l hlt,natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)⟩
    have hj' := Finset.mem_range.mp hj
    have hh := Nat.mul_le_mul_right C hlt
    rw [Nat.succ_mul] at hh
    have hlt' : l*C+j < M*C := by omega
    exact (corrected_degrees (by rw [fixed_power,natDegree_X_pow]; have := position_le hj' hl; omega)
      (by rw [fixed_power,natDegree_X_pow]; exact (position_le hj' hl).trans hw)
      (hf _ hlt').degree (hg _ hlt').degree).2
  obtain ⟨Z,hz,hp⟩ := block_horner (hw'.include off.stride) small hd
  exact ⟨Z,(hu.then_do hw').then_do hz,hp⟩

end
end MultiplicationBudget.TaperedConstruction
