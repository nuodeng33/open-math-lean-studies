import Mathlib.Data.Nat.Basic

namespace PoleBand

structure Band where
  p : ℕ
  m : ℕ
  r : ℕ
  b : ℕ
  hp : 2 ≤ p
  hm : 2 ≤ m
  hr : 1 ≤ r
  upper : r ≤ p
  final : b+r = 2*p+1

namespace Band
variable (B : Band)

def start (i : ℕ) : ℕ := min (B.m * (B.p-i)) (B.b+1-i)
def stop (i : ℕ) : ℕ := B.b+1-i

theorem shift (i : ℕ) : B.start (i+1) ≤ B.start i - 1 := by
  have h := B.hm
  unfold start
  by_cases e : i < B.p
  · rw [show B.p-i = (B.p-(i+1))+1 by omega,Nat.mul_add,Nat.mul_one]
    omega
  · rw [show B.p-(i+1)=0 by omega,Nat.mul_zero]
    omega

theorem endpoint : B.start (B.p-1) ≥ 2 ∧ B.start B.p = 0 := by
  have := B.hm
  have := B.upper
  have := B.final
  have := B.hp
  unfold start
  rw [show B.p-(B.p-1)=1 by omega,Nat.mul_one,Nat.sub_self,Nat.mul_zero]
  omega

theorem tail {i j : ℕ} (hi : B.b < i) (hj : B.r ≤ j) :
    2*B.p+2 ≤ i+j := by
  have := B.final
  omega

theorem split (h : B.b ≤ B.m*(B.p-1)+1) :
    B.start 0 = B.stop 0 ∧ B.b+1 ≤ B.m*B.p ∧
    (B.start 1 = B.stop 1 ↔ B.b ≤ B.m*(B.p-1)) := by
  have := B.hm
  have := B.hp
  have e : B.m*B.p = B.m*(B.p-1)+B.m := by
    rw [←Nat.mul_succ,show (B.p-1).succ=B.p by omega]
  unfold start stop
  simp only [Nat.sub_zero]
  omega

theorem surviving (h : B.b ≤ B.m*(B.p-1)+1) {i j u : ℕ}
    (active : B.start i < B.stop i) (height : u = 2*B.p-1)
    (range : i+j+u ≤ 2*B.p) :
    i = 1 ∧ j = 0 ∧ B.b = B.m*(B.p-1)+1 := by
  have := B.hp
  obtain ⟨h₀,_,h₁⟩ := B.split h
  have hi : i ≠ 0 := by intro hh;rw [hh,h₀] at active; omega
  have hi₁ : i = 1 := by omega
  rw [hi₁] at active
  have h₂ : B.start 1 ≠ B.stop 1 := Nat.ne_of_lt active
  omega

end Band
end PoleBand
