import PoleBand

namespace PoleGrid
open PoleBand

theorem long (p m r e d s c : ℕ)
    (hr : e+r=p) (hm : e+3 ≤ m)
    (hc : (e+2)*s+c ≤ (m-e-2)*d)
    (i : ℕ) (lo : i+r ≤ p+1) :
    (i+1)*s+c ≤ (m-1-i)*d := by
  have left := Nat.mul_le_mul_right s (show i+1 ≤ e+2 by omega)
  have right := Nat.mul_le_mul_right d (show m-e-2 ≤ m-1-i by omega)
  omega

theorem above (B : Band)
    (i j u : ℕ) (hi : B.p ≤ i) (hj : B.r ≤ j) (h : 2*B.p ≤ u ∨ B.b < i) :
    2*B.p+1 < i+j+u := by
  have := B.hp
  rcases h with h | h
  · omega
  · have := B.tail h hj
    omega

theorem filter (B : Band) (h : B.b ≤ B.m*(B.p-1))
    (i j u : ℕ) (active : B.start i < B.stop i) (height : u = 2*B.p-1) :
    2*B.p < i+j+u := by
  have h' : B.b ≤ B.m*(B.p-1)+1 := by omega
  apply Nat.lt_of_not_ge
  intro small
  have := B.surviving h' active height small
  omega

theorem order (B : Band) (h : B.b ≤ B.m*(B.p-1)+1)
    {i a : ℕ} (hs : i+a=B.p) :
    B.start i ≤ B.m*a ∧ B.stop i ≤ B.m*B.p ∧
    B.start (i+1) ≤ B.start i - 1 ∧
    B.start (B.p-1) ≥ 2 ∧ B.start B.p = 0 := by
  have := (B.split h).2.1
  refine ⟨?_,?_,B.shift i,B.endpoint⟩
  · unfold Band.start
    rw [show B.p-i = a by omega]
    exact min_le_left _ _
  · unfold Band.stop
    omega

theorem boundary (B : Band) (h : B.b ≤ B.m*(B.p-1)+1)
    {i j u : ℕ} (active : B.start i < B.stop i)
    (height : u = 2*B.p-1) (range : i+j+u ≤ 2*B.p) :
    i = 1 ∧ j = 0 ∧ B.r + B.m*(B.p-1) = 2*B.p ∧
     B.start 1 = B.m*(B.p-1) ∧ B.stop 1 = B.m*(B.p-1)+1 := by
  have := B.surviving h active height range
  have := B.final
  unfold Band.start Band.stop
  omega

end PoleGrid
