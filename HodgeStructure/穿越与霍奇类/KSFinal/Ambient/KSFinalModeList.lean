import KSFinalModes

namespace KSFinal
noncomputable section

open Polynomial
namespace Forms

variable {K I N : Type*} [Field K] [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K] (F : Family K I (Square K N))
    (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

/-- A joint sign space is indexed by the total number of negative signs and
    whether the marked direction has a negative sign. -/
def present (k : ℕ) (b : Bool) := k ≤ 8 ∧ k%2 = 0 ∧ (b = true → 0 < k)

def weightEigenvalue (a : K) (k : ℕ) (b : Bool) : K :=
  if k = 8 then
    if b then 44+2*a else 16+30*a
  else if b then 4*(k:K)-20+2*a else 4*(k:K)-16-2*a

def demand (K : Type*) [Field K] (k : ℕ) (b : Bool) : K :=
  if k = 8 ∧ b = true then 1 else 0

omit [Invertible (2:K)] [CharZero K] in
theorem choose_mode (j : I) (hd : Fintype.card I = 9) (k : ℕ) (b : Bool)
    (h : present k b) :
    ∃ s : Finset I, s.card = k ∧ decide (j ∈ s) = b := by
  let T := Finset.univ.erase j
  have ht : T.card = 8 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hd]
  cases b
  · obtain ⟨s,hs,hk⟩ := Finset.exists_subset_card_eq (show k ≤ T.card by rw [ht]; exact h.1)
    have hj : j ∉ s := fun e => Finset.notMem_erase _ _ (hs e)
    exact ⟨s,hk,by simp [hj]⟩
  · have hp := h.2.2 rfl
    have hm := h.1
    obtain ⟨s,hs,hk⟩ := Finset.exists_subset_card_eq (show k-1 ≤ T.card by omega)
    have hj : j ∉ s := fun e => Finset.notMem_erase _ _ (hs e)
    exact ⟨insert j s,by rw [Finset.card_insert_of_notMem hj];omega,by simp⟩

variable (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
    (hn : Fintype.card N = 32) (hd : Fintype.card I = 9)
include hf hn hd

theorem response_value (j : I) (a : K) (s : Finset I) (x : Square K N)
    (hx : F.signs s x) (he : (adjoint C hc).ρ x = x) :
    readWeight F C hc j a x = weightEigenvalue a s.card (decide (j ∈ s)) • x := by
  rw [weighted_formula F C hc hf hn j a x he, full_signal F C hc hf hn hd s x hx he,
    line_value F C hc hf hn hd j s x hx he,hx j]
  by_cases h8 : s.card=8 <;> by_cases hj : j ∈ s <;>
    simp only [weightEigenvalue,h8,hj,not_true_eq_false,not_false_eq_true,decide_eq_true_eq,
      ↓reduceIte, and_false,and_true,smul_zero,zero_sub,smul_neg,
      neg_neg,← neg_smul,← sub_smul,smul_smul,← add_smul] <;>
    congr 1 <;> ring

theorem projection_value (j : I) (s : Finset I) (x : Square K N)
    (hx : F.signs s x) (he : (adjoint C hc).ρ x = x) :
    (eraseAxis F j).proj (tr K N) x = demand K s.card (decide (j ∈ s)) • x := by
  rw [target_value F C hc hf hn hd j s x hx he,demand]
  by_cases h8 : s.card=8 <;> by_cases hj : j ∈ s <;> simp [h8,hj]

end Forms
end
end KSFinal
