import TailBinomial

namespace FixedTail

open FixedFlag

/- Precise numerical restriction inequality for every higher row. -/
structure Rows (f : Flag) where
  row : ℕ → ℕ → ℕ
  first : ∀ t, row 0 t = f.t t
  large : ∀ i, EventuallyZero (row i)
  trace : ∀ i t, row (i+1) t ≤ row i t + row (i+1) (t+1)

theorem cumulative {f : Flag} (h : Rows f) (d i k : ℕ) :
    h.row (d+1) i ≤ sum (fun j => h.row d (i+j)) k + h.row (d+1) (i+k) := by
  induction k with
  | zero => simp [sum]
  | succ k ih =>
    rw [sum, ← Nat.add_assoc i k, Nat.add_assoc]
    exact ih.trans (Nat.add_le_add_left (h.trace d (i+k)) _)

theorem sum_mono {a b : ℕ → ℕ} (hab : ∀ i, a i ≤ b i) (k : ℕ) :
    sum a k ≤ sum b k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Nat.add_le_add ih (hab k)

theorem row_cap {f : Flag} (h : Rows f) (d i : ℕ) :
    h.row d i ≤ cap d (level f) i := by
  induction d generalizing i with
  | zero =>
    rw [h.first, cap, Nat.add_zero, Nat.choose_one_right]
    exact start f i
  | succ d ih =>
    obtain ⟨n,hi,h₀⟩ := h.large (d+1) i
    have g := cumulative h d i (n-i)
    rw [Nat.add_sub_of_le hi,h₀,Nat.add_zero] at g
    have a := sum_mono (a := fun j => h.row d (i+j))
      (b := fun j => cap d (level f) (i+j)) (fun j => ih (i+j)) (n-i)
    exact (g.trans a).trans ((Nat.le_add_right _ _).trans
      (le_of_eq (boundary d (level f) i (n-i))))

theorem interval {f : Flag} (h : Rows f) (d i k : ℕ) :
    sum (fun j => h.row d (i+j)) k + cap (d+1) (level f) (i+k) ≤
    cap (d+1) (level f) i := by
  refine le_trans ?_ (le_of_eq (boundary d (level f) i k))
  exact Nat.add_le_add_right (sum_mono (fun j => row_cap h d (i+j)) k) _

theorem limit {f : Flag} (h : Rows f) (d i k : ℕ) :
    sum (fun j => h.row d (i+j)) k ≤ k * cap d (level f) 0 := by
  induction k with
  | zero => simp [sum]
  | succ k ih =>
    rw [sum,Nat.add_mul,one_mul]
    exact Nat.add_le_add ih ((row_cap h d (i+k)).trans (constant_cap _ _ _))

theorem obstruction_count {f : Flag} (h : Rows f) (d i k : ℕ)
    (obstruction : ℕ) (bound : obstruction ≤ sum (fun j => h.row d (i+j)) k) :
    obstruction + cap (d+1) (level f) (i+k) ≤ cap (d+1) (level f) i ∧
    obstruction ≤ k * cap d (level f) 0 :=
  ⟨(Nat.add_le_add_right bound _).trans (interval h d i k),bound.trans (limit h d i k)⟩

end FixedTail
