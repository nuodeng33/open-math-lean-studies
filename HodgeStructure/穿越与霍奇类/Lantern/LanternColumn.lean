import LanternCharge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Lantern

variable {p l : ℕ}

theorem bound (f : ℕ → Bool) (k m : ℕ) : code f k m < 2^m := by
  induction m generalizing k with
  | zero => simp [code]
  | succ m ih =>
    have h := ih (k+1)
    rw [code,Nat.bit_val,pow_succ]
    cases f k <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

def layers (p : ℕ) (c : Fin (width p) → ℕ) (j : ℕ) :=
  code (fun i => if h : i < width p then decide (j < c ⟨i,h⟩) else false) 0 (width p)

theorem layer_bit (c : Fin (width p) → ℕ) (j : ℕ) (i : Fin (width p)) :
    (layers p c j).testBit i.val = decide (j < c i) := by
  unfold layers
  rw [bit _ _ _ _ i.isLt]
  simp [i.isLt]

theorem layer_sum (c : Fin (width p) → ℕ) (h : ∀ i, c i ≤ l) (i : Fin (width p)) :
    tally (fun j : Fin l => layers p c j.val) i.val = (c i : ℤ) := by
  unfold tally
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    if (layers p c j).testBit i.val then (1:ℤ) else 0) l]
  simp only [layer_bit,decide_eq_true_eq,Finset.sum_boole]
  have eq : (Finset.range l).filter (fun j => j < c i) = Finset.range (c i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    have hl := h i
    omega
  rw [eq,Finset.card_range]

def fits (p l : ℕ) (z : Fin (width p) → ℤ) :=
  ∃ v : Fin l → ℕ, (∀ j, (mask p).testBit (v j) = true) ∧
    (∀ i : Fin (width p), 2*tally v i.val - (l:ℤ) = z i)

theorem realize (hp : rangeP p) (hs : p≤13)
    (z : Fin (width p) → ℤ) (h : ∀ i, -(l:ℤ) ≤ z i ∧ z i ≤ l ∧ (z i-l)%2=0) :
    fits p l z := by
  let c : Fin (width p) → ℕ := fun i => ((z i+l)/2).toNat
  have hc : ∀ i, c i ≤ l := by
    intro i
    have w := h i
    dsimp only [c]
    omega
  refine ⟨fun j => layers p c j.val, ?_, ?_⟩
  · intro j
    exact List.all_eq_true.mp (small hp hs) _ (List.mem_range.mpr (bound _ _ _))
  · intro i
    rw [layer_sum c hc i]
    have w := h i
    dsimp only [c]
    omega

end Lantern
