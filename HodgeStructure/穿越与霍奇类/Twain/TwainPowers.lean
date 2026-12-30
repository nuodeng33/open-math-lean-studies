import TwainCharts
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

namespace Twain

theorem chart_data (n : ℕ) (h : n=4 ∨ n=6) :
    2*n-2 ≥ 6 ∧ 2*n-3 = (2*n-2)-1 ∧
    (2*n*((n-(n-1))%n))/n-1=1 ∧
    (2*n*((n-1)%n))/n-1=2*n-3 ∧
    1+(n-1)=n ∧ 2*n/n=2 := by
  rcases h with rfl|rfl <;> decide

theorem covered (n m : ℕ) (h : n=4 ∨ n=6) (r : 1≤m) (b : m≤5) :
    m < 2*n-2 ∧ m+1 ≤ 2*n-2 ∧ (m+1)/2 ≤ 3 := by
  have t := chart_data n h
  omega

theorem chooseTwo (m j : ℕ) (h : m≤5) (b : j≤m) :
    j≤2 ∨ m-j ≤2 := by omega

theorem allLow {m : ℕ} (P : ℕ → Prop)
    (zero : P 0) (one : P 1) (two : 2≤m → P 2) :
    ∀ k ≤ m, k ≤ 2 → P k := by
  intro k hk b
  have q : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases q with rfl|rfl|rfl
  · exact zero
  · exact one
  · exact two hk

theorem supply {m : ℕ} (h : m≤5) (P : ℕ → Prop)
    (low : ∀ k ≤ m, k≤2 → P k)
    (turn : ∀ k ≤ m, P (m-k) → P k) (k : ℕ) (hk : k≤m) : P k := by
  rcases chooseTwo m k h hk with a|a
  · exact low k hk a
  · exact turn k hk (low _ (Nat.sub_le _ _) a)

theorem synthesize {m : ℕ} (h : m≤5) (P : ℕ → Prop)
    (zero : P 0) (one : P 1) (two : 2≤m → P 2)
    (turn : ∀ k ≤ m, P (m-k) → P k) (k : ℕ) (hk : k≤m) : P k :=
  supply h P (allLow P zero one two) turn k hk

theorem central {m : ℕ} (h : m≤4) : m/2 ≤ 2 ∧ m-m/2 ≤ 2 := by omega

theorem onlyMiddle {m j : ℕ} (h : m≤6) (hj : j≤m)
    (a : 2 < j) (b : 2 < m-j) : m=6 ∧ j=3 := by omega

theorem fifth {G : Type*} [AddCommGroup G] (e w : G) (h : w + (3:ℕ) • e = 0) :
    (w + (5:ℕ) • e) + (-e + -e) = 0 := by
  calc
    _ = w + (3:ℕ) • e := by abel
    _ = 0 := h

end Twain
