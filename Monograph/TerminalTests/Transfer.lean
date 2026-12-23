module

public import TerminalTests.Test

@[expose] public section
namespace MultiplicationBudget.TerminalTests
open Pools WitnessCodes Finset
noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal
variable {Ω S : Type} [Fintype Ω] [Nonempty Ω] [Fintype S] [Nonempty S]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable {r h m u n a d : ℕ} {Y : S → ℕ} {X : Ω → Fin m → ℕ} {ρ w c b : ℝ}

def integer (X : Ω → Fin m → ℕ) (ω : Ω) (i : Fin m) : ℤ := X ω i

omit [Nonempty Ω] in
theorem patterns (cmp : Compared u w c Y X) (arity : 8*r ≤ u)
    (cap : ∀ v, Packing.atom Y v ≤ ρ) (pos : 0 ≤ ρ) (cost : 1 ≤ ρ*w^8)
    (ww : 1 ≤ w) (G : Set Ω) (h : ℕ) :
    PatternBound (chance Ω) G (integer X) h r ρ (c^(2*r)) := by
  intro e inj F _ U V allowed
  have card : Fintype.card (Labels r) = 2*r := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]
  have le := cmp (Labels r) (by omega) e inj (succeeds F U V) _
    (fun _ => bit_nonneg _) (arbitrary (fun j => (allowed j).1)
      (fun j => (allowed j).2.1) cap pos cost ww)
  rw [card,mul_comm] at le
  rw [probability]
  exact (Packing.avg_mono fun _ => bit_mono And.right).trans le

theorem failure_bound (cmp : Compared u w c Y X) (arity : 8*h^2 ≤ u)
    (cap : ∀ v, Packing.atom Y v ≤ ρ) (pos : 0 ≤ ρ) (hi : ρ ≤ 1) (cost : 1 ≤ ρ*w^8)
    (ww : 1 ≤ w) (cp : 0 ≤ c) (size : m ≤ n) (large : 3 ≤ h) :
    (𝔼 ω, bit (failure h (integer X ω))) ≤
      (4:ℝ)^(h^2)*n^(2*h^2)*ρ^(h^2-h)*c^(2*h^2) := by
  have : IsProbabilityMeasure (chance Ω) := normalized
  have le := union_bound (patterns cmp arity cap pos cost ww Set.univ h) pos hi
    (by positivity) (by simpa using size : Fintype.card (Fin m) ≤ n) large
  rw [probability] at le
  simpa only [Set.mem_univ,true_and] using le

end
end MultiplicationBudget.TerminalTests
