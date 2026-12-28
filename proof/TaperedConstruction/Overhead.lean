module

public import TaperedConstruction.Geometry

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction.Geometric
open Polynomial
noncomputable section

open Rows BudgetAsymptotics.Circuit

theorem overhead {s k b : ℕ} (hs : 1 ≤ s) (hk : k ≤ s) (hb : b ≤ 4*s) :
    s*(15*b+1) + 2^k*(9*b) + (k+1)*(15*b+2*s+4) + (3*b+1) ≤
      1000*s^2*2^k := by
  have hq : 1 ≤ (2:ℕ)^k := by exact Nat.succ_le_of_lt (by positivity)
  have hs' : s ≤ s^2 := by nlinarith
  have hh := Nat.mul_le_mul (show k+1 ≤ 2*s by omega) (show 15*b+2*s+4 ≤ 66*s by omega)
  have h₁ := Nat.mul_le_mul_left s (show 15*b+1 ≤ 61*s by omega)
  have h₂ := Nat.mul_le_mul_left (2^k) (show 9*b ≤ 36*s^2 by omega)
  have h₃ := Nat.mul_le_mul_left (s^2) hq
  linarith only [hh,h₁,h₂,h₃,hs',hb,hs,Nat.zero_le (s^2)]

def capCost (M s k : ℕ) :=
  totalCost M s k + s*M + top s k + 1000*s^2*2^k

namespace Geometry

variable {s k M : ℕ} (g : Geometry M s k)

theorem budget_le {b : ℕ} (hs : 2 ≤ s) (hb : b ≤ 4*s) :
    budget (scheme M s k g.positive) s (top s k) b (layout M 0 s k) ≤ capCost M s k := by
  have hk : k+1 ≤ s := by have := g.depth; omega
  have he := overhead (show 1 ≤ s by omega) (show k ≤ s by omega) hb
  have hc := cost_le (M := M) (a := 0) (k := k) b (le_refl s)
  rw [budget,capCost,←g.cost_identity]
  linarith only [he,hc,Nat.mul_le_mul_right M hk]

theorem exact {m b : ℕ} (hs : 2 ≤ s) (hb : b ≤ 4*s)
    (hr : m^2 ≤ 2^b) (budget : capCost M s k ≤ m) : Through m g.target := by
  apply g.exact_bound hr _ ((g.budget_le hs hb).trans budget)
  unfold capCost at budget
  omega

end Geometry
end
end MultiplicationBudget.TaperedConstruction.Geometric
