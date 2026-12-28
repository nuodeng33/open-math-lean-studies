module

public import TerminalTests.Natural

@[expose] public section
namespace MultiplicationBudget.TerminalTests
open Pools WitnessCodes Finset
noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal
variable {Ω S : Type} [Fintype Ω] [Nonempty Ω] [Fintype S] [Nonempty S]
variable {r h m u n a d : ℕ} {Y : S → ℕ} {X : Ω → Fin m → ℕ} {ρ w c b : ℝ}
open Specialization
variable {states : ℕ → Finset ℕ → Prop} {k l e t : ℕ}

theorem Ready.extract (ok : Ready n d h m u ρ b w c) (cmp : Compared u w c Y X)
    (cap : ∀ v, Packing.atom Y v ≤ ρ) (stage : Stage states k X)
    (enough : 2*a ≤ m) (room : 2048*h^4*(3*h^2) ≤ a) :
    ∃ D A, states k D ∧ A ⊆ D ∧ A.card = a ∧ (∀ i ∈ A, d < i) ∧
      Packing.Multiplicity A (3*h^2) ∧ Expands A := by
  obtain ⟨ω,big,clean,good⟩ := ok.select cmp cap (fun ω => (stage ω).1) enough
  obtain ⟨A,inc,num⟩ := exists_subset_card_eq big
  obtain ⟨_,D,hit,mem⟩ := stage ω
  refine ⟨D,A,hit,?_,num,?_,Packing.controlled (fun bad => clean (bad.mono inc)),
    grows inc clean good (by rwa [num])⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp (inc hz)
    exact mem i
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (inc hz)
  exact (mem_filter.mp hi).2

theorem Expands.cut {A D : Finset ℕ} (growth : Expands A)
    (constraint : Constraint D k l d t) (sub : A ⊆ D) (high : ∀ i ∈ A, d < i)
    (reserve : (k+2)*A.card+e ≤ (k+2)*(2*l+1))
    (budget : CutRanks.totalCost (k+l) ≤ d+t+e) :
    A.card^2 ≤ 17*e := by
  obtain ⟨M,size,fee⟩ := constraint.high sub high
  have many : A.card ≤ M.card := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k+2)
    omega
  exact (growth M many).trans (Nat.mul_le_mul_left _ (by omega))


/-- A single terminal sampling law forces quadratic expenditure at
the cut. The multiplicity factor has disappeared from the conclusion. -/
theorem Ready.necessary (ok : Ready n d h m u ρ b w c) (cmp : Compared u w c Y X)
    (cap : ∀ v, Packing.atom Y v ≤ ρ) (stage : Stage states k X)
    (enough : 2*a ≤ m) (room : 2048*h^4*(3*h^2) ≤ a)
    {fees : ℕ → ℕ} {initial : ℕ → Finset ℕ}
    (game : Branches (k+l) d fees initial states) (le : t ≤ k)
    (reserve : (k+2)*a+e ≤ (k+2)*(2*l+1))
    (budget : CutRanks.totalCost (k+l) ≤ d+(∑ j ∈ range t, fees j)+e) :
    a^2 ≤ 17*e := by
  obtain ⟨D,A,hit,sub,num,high,_,grow⟩ := ok.extract cmp cap stage enough room
  rw [←num] at reserve ⊢
  exact grow.cut (game.cut _ _ rfl _ hit _ le) sub high reserve budget

end
end MultiplicationBudget.TerminalTests
