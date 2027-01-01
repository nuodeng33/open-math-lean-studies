import HbReturn
import Mathlib.Tactic.FinCases

namespace HiggsBlocks

def data (inf : Bool) (i : ℕ) : ℕ :=
  match i%6 with
  | 0 => if inf then 12 else 8
  | 1 => if inf then 4 else 8
  | 3 => if inf then 8 else 4
  | 5 => if inf then 4 else 8
  | _ => 0

def Levels (input : ℕ → ℕ) (inf : Bool) (c : Fin 6) (m b : ℕ → ℕ) : Prop :=
  (∀ i < 6, input i = m i + m ((i+c.val)%6) + m ((i+6-c.val)%6) + b i) ∧
  (∀ i < 6, b i ≤ m ((i+2*c.val)%6) + m ((i+12-2*c.val)%6)) ∧
  (∑ i ∈ Finset.range 6, m i) = 8 ∧ (∑ i ∈ Finset.range 6, b i) = 4 ∧
  (inf = true → b 3 = 4)

theorem sum_six (m : ℕ → ℕ) :
    (∑ i ∈ Finset.range 6, m i) = m 0 + m 1 + m 2 + m 3 + m 4 + m 5 := by
  simp [Finset.sum_range_succ]

end HiggsBlocks
