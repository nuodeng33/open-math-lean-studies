module

public import TaperedConstruction.Fit

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction.Geometric
open Polynomial
noncomputable section

open Rows BudgetAsymptotics.Circuit

structure Geometry (M s k : ℕ) : Prop where
  positive : 0 < M
  depth : 2*k ≤ s
  small : 2^k*(s+1)^2 ≤ 2^s
  large : 512*2^s ≤ (M*2^k)*s^2
  tail : s^2 ≤ 2^k

def top (s k : ℕ) := 8*2^(s-k)
def guard (M s k : ℕ) := top s k * (M*2^k)
def totalCost (M s k : ℕ) := (s+1)*(M*2^k) + M

namespace Geometry
variable {M s k : ℕ} (g : Geometry M s k)

def target (g : Geometry M s k) :=
  length (scheme M s k g.positive) (layout M 0 s k) + guard M s k

include g in
theorem top_mul : top s k * 2^k = 8 * 2^s := by
  have := g.depth
  rw [top,Nat.mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]

include g in
theorem top_le : top s k ≤ M*2^k := by
  apply Nat.le_of_mul_le_mul_right _ (show (0:ℕ)<2^k by positivity)
  rw [g.top_mul]
  exact (Nat.mul_le_mul_right _ (by decide : 8 ≤ 512)).trans
    (g.large.trans (Nat.mul_le_mul_left _ g.tail))

theorem feasible :
    Fits (scheme M s k g.positive) s (guard M s k) 0 (layout M 0 s k) := by
  apply Tail.fit
  have hv := g.depth
  refine ⟨g.positive,by omega,le_rfl,by omega,fun t ht => half g.positive ht,?_,
    Or.inl rfl,g.small,g.large,?_⟩
  · intro t _
    rw [Nat.zero_add]
    rfl
  · rw [guard,top,scheme_initial]
    ring

theorem cap_le : (scheme M s k g.positive).cap s ≤ g.target := by
  have front {u : Row} {l : List Row} {p : Widths} {s z a : ℕ}
      (h : Fits p s z a (u::l)) :
      p.cap u.depth ≤ length p (u::l) + z := by
    cases h with
    | cons _ hr _ => rw [length]; omega
  have hh := g.feasible
  rw [target]
  cases k with
  | zero => rw [layout] at hh ⊢; exact front hh
  | succ k => rw [layout] at hh ⊢; exact front hh

theorem cost_identity : (scheme M s k g.positive).N s + M*2^k = totalCost M s k := by
  rw [scheme_height _ (show k ≤ s by have := g.depth; omega),totalCost]
  ring

theorem target_bounds :
    (totalCost M s k)^2 ≤ g.target + totalCost M s k * (M*2^k) + (M*2^k)^2 ∧
    g.target ≤ (totalCost M s k)^2 := by
  let p := scheme M s k g.positive
  have h := length_bounds (p := p) (l := layout M 0 s k) (s := s)
    (fun _ => rfl) depth_le (by
      unfold p
      rw [scheme_initial,scheme_height _ (show k ≤ s by have := g.depth; omega)]
      omega)
  unfold p at h
  rw [scheme_initial] at h
  rw [target,guard,← g.cost_identity]
  have h₁ := Nat.mul_le_mul_right (M*2^k) g.top_le
  constructor
  · linarith only [h.1,Nat.zero_le (top s k * (M*2^k))]
  · linarith only [h.2,h₁,Nat.zero_le ((scheme M s k g.positive).N s*(M*2^k))]

theorem exact_bound {m b : ℕ} (hr : m^2 ≤ 2^b) (ht : totalCost M s k ≤ m)
    (hb : budget (scheme M s k g.positive) s (top s k) b (layout M 0 s k) ≤ m) :
    Through m g.target := by
  have hu := g.target_bounds.2.trans ((Nat.pow_le_pow_left ht 2).trans hr)
  exact g.feasible.through hu g.cap_le rfl (by rw [scheme_initial];rfl) hb

end Geometry
end
end MultiplicationBudget.TaperedConstruction.Geometric
