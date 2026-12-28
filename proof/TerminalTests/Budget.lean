module

public import TerminalTests.Transfer

@[expose] public section
namespace MultiplicationBudget.TerminalTests
open Pools WitnessCodes Finset
noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal
variable {Ω S : Type} [Fintype Ω] [Nonempty Ω] [Fintype S] [Nonempty S]
variable {r h m u n a d : ℕ} {Y : S → ℕ} {X : Ω → Fin m → ℕ} {ρ w c b : ℝ}

def charge (h n : ℕ) (ρ c : ℝ) := (4:ℝ)^(h^2)*n^(2*h^2)*ρ^(h^2-h)*c^(2*h^2)

omit [Nonempty Ω] in
lemma equality_charge (cmp : Compared u w c Y X) (arity : 8*h^2 ≤ u)
    (cap : ∀ v, Packing.atom Y v ≤ ρ) (pos : 0 ≤ ρ) (hi : ρ ≤ 1) (cost : 1 ≤ ρ*w^8)
    (ww : 1 ≤ w) (cp : 0 ≤ c) (size : m ≤ n) (large : 3 ≤ h) :
    (𝔼 ω, countEqual (h^2-1) (X ω)) ≤ charge h n ρ c := by
  have eq : h^2-1+1 = h^2 := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have le := cmp.equal_bound (show 8*(h^2-1+1) ≤ u by rwa [eq]) cap pos cost ww cp
  rw [eq,mul_pow] at le
  refine le.trans ?_
  have ma : (m:ℝ)^(2*h^2) ≤ 4^(h^2)*n^(2*h^2) :=
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr size) _).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  have mb : ρ^(h^2-1) ≤ ρ^(h^2-h) := pow_le_pow_of_le_one pos hi (by omega)
  exact (mul_le_mul
    (mul_le_mul_of_nonneg_right ma (by positivity : 0 ≤ c^(2*h^2))) mb
    (by positivity) (by positivity)).trans_eq (by unfold charge;ring)

omit [Fintype Ω] [Nonempty Ω] in
lemma dichotomy {ω : Ω} (inj : Function.Injective (X ω)) (size : 2*a ≤ m)
    (forced : a ≤ (above d (X ω)).card → ¬Packing.Repeated (above d (X ω)) (r+1) →
      failure h (integer X ω)) :
    (m:ℝ) ≤ 2*countSmall d (X ω) + m*countEqual r (X ω) +
      m*bit (failure h (integer X ω)) := by
  by_cases bad : failure h (integer X ω)
  · rw [bit_yes bad,mul_one]
    have := countSmall_nonneg d (X ω)
    have := countEqual_nonneg r (X ω)
    exact le_add_of_nonneg_left (by positivity)
  rw [bit_no bad,mul_zero,add_zero]
  exact deterministic inj size (fun big => by_contra fun good => bad (forced big good))

lemma finite_failure (cmp : Compared u w c Y X) (arity : 8*h^2 ≤ u)
    (cap : ∀ v, Packing.atom Y v ≤ ρ) (pos : 0 ≤ ρ) (hi : ρ ≤ 1) (cost : 1 ≤ ρ*w^8)
    (ww : 1 ≤ w) (cp : 0 ≤ c) (size : m ≤ n) (large : 3 ≤ h) :
    (𝔼 ω, bit (failure h (integer X ω))) ≤ charge h n ρ c := by
  let : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  exact failure_bound cmp arity cap pos hi cost ww cp size large

end
end MultiplicationBudget.TerminalTests
