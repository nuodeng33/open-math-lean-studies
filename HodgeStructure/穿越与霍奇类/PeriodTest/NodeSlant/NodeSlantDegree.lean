import NodeSlantWords

namespace NodeSlant
noncomputable section

open Function

variable {g r : ℕ}

def height (w : Word g r) : ℕ := ∑ a, if (w a).1 then 1 else 0

def Capped (x : Tensor g r) (k : ℕ) : Prop :=
  ∀ w, k < height w → x w = 0

theorem height_le (w : Word g r) : height w ≤ r := by
  have h : height w ≤ ∑ _a : Fin r, (1:ℕ) := by
    apply Finset.sum_le_sum
    intro a _
    split <;> decide
  simpa using h

theorem height_up (w : Word g r) (a : Fin r) (i j : Fin g) (hw : w a = e i) :
    height (update w a (f j)) = height w + 1 := by
  unfold height
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ (fun b => if (w b).1 then 1 else 0) (Finset.mem_univ a)]
  simp only [hw, update_self, f, e]
  simp only [Bool.false_eq_true, ite_false, ite_true, zero_add]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  simp only [update_of_ne (Finset.mem_erase.mp hb).1]

theorem cap_single (x : Tensor g r) {k : ℕ} (hc : Capped x (k+1)) (i j : Fin g) :
    Capped (raiseOne x i j) k := by
  intro w hw
  refine Finset.sum_eq_zero fun a _ => ?_
  unfold row
  split
  · rename_i ha
    apply hc
    rw [height_up w a i j ha]
    omega
  · rfl

theorem cap_raise (x : Tensor g r) {k : ℕ} (hc : Capped x (k+1)) (i j : Fin g) :
    Capped (raiseSym x i j) k := by
  intro w hw
  rw [raiseSym, cap_single x hc i j w hw, cap_single x hc j i w hw, zero_add]

end
end NodeSlant
