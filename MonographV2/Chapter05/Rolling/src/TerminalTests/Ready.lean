module

public import TerminalTests.Budget

@[expose] public section
namespace MultiplicationBudget.TerminalTests
open Pools WitnessCodes Finset
noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal
variable {Ω S : Type} [Fintype Ω] [Nonempty Ω] [Fintype S] [Nonempty S]
variable {r h m u n a d : ℕ} {Y : S → ℕ} {X : Ω → Fin m → ℕ} {ρ w c b : ℝ}

structure Ready (n d h m u : ℕ) (ρ b w c : ℝ) : Prop where
  large : 3 ≤ h
  size : m ≤ n
  live : 0 < m
  arity : 8*h^2 ≤ u
  pos : 0 ≤ ρ
  hi : ρ ≤ 1
  ww : 1 ≤ w
  cp : 0 ≤ c
  low : ((d:ℝ)+1)*ρ ≤ b
  single : 1 ≤ b*w^4
  double : 1 ≤ ρ*w^8
  small : 2*(c*b) + 2*charge h n ρ c < 1

theorem Ready.select (ok : Ready n d h m u ρ b w c) (cmp : Compared u w c Y X)
    (cap : ∀ v, Packing.atom Y v ≤ ρ) (inj : ∀ ω, Function.Injective (X ω))
    (enough : 2*a ≤ m) :
    ∃ ω, a ≤ (above d (X ω)).card ∧ ¬Packing.Repeated (above d (X ω)) (h^2) ∧
      ¬failure h (integer X ω) := by
  by_contra! forced
  have large := ok.large
  have positive : 0 < h^2 := by positivity
  have narrow : 4 ≤ u := by have := ok.arity;omega
  have first := cmp.small_bound narrow cap ok.pos ok.low ok.single ok.ww
  have same := equality_charge cmp ok.arity cap ok.pos ok.hi ok.double ok.ww ok.cp ok.size large
  have cert := finite_failure cmp ok.arity cap ok.pos ok.hi ok.double ok.ww ok.cp ok.size large
  have le := Packing.avg_ge fun ω => dichotomy (r := h^2-1) (inj ω) enough
    (d := d) (h := h) (by rw [Nat.sub_add_cancel positive];exact forced ω)
  simp only [Finset.expect_add_distrib,←Finset.mul_expect] at le
  have mp : (0:ℝ) < m := by exact_mod_cast ok.live
  linarith only [le,first,mul_le_mul_of_nonneg_left same mp.le,
    mul_le_mul_of_nonneg_left cert mp.le,mul_lt_mul_of_pos_left ok.small mp]

end
end MultiplicationBudget.TerminalTests
