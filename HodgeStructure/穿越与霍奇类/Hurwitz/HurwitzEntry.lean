import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

namespace Hurwitz


structure Entry where
  moved : ℕ
  bias : ℤ
  tag : ℕ
deriving DecidableEq, Repr

def allowed (a : Entry) : Prop :=
  a.tag ≤ 1 ∧ a.moved ≤ 8 ∧
  (a.tag = 0 → 1 ≤ a.moved ∧ a.bias = 0) ∧
  (a.tag = 1 → 4 ≤ a.moved ∧ 4 + a.bias ≤ a.moved ∧
       (4 + a.bias = a.moved → a.bias % 2 = 0))

instance checked (a : Entry) : Decidable (allowed a) := by
  unfold allowed
  infer_instance

def loss (a : Entry) : ℤ := (a.moved : ℤ) - 1 - 3 * (a.tag : ℤ) - a.bias

theorem nonnegative {a : Entry} (h : allowed a) : 0 ≤ loss a := by
  unfold allowed at h
  unfold loss
  omega

theorem lossless {a : Entry} (h : allowed a) (e : loss a = 0) :
    a.bias % 2 = 0 := by
  unfold allowed at h
  unfold loss at e
  omega

theorem local_zero {a : Entry} (h : allowed a) (e : loss a = 0) :
    0 ≤ a.bias ∧ (a.tag = 0 → a.moved = 1) := by
  unfold allowed at h
  unfold loss at e
  omega

end Hurwitz
