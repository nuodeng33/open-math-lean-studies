module

public import Pools.Transfer

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {J I A K Ω T S R : Type} [Fintype I] [DecidableEq I]
  [Fintype Ω] [Fintype T] [Fintype S] [Fintype R]
  [Fintype A] [Nonempty A] [Fintype K] [Nonempty K]
  {w a b c B : ℝ} {n : ℕ} {X : Ω → A → ℕ} {Y : S → ℕ}
  {Z : T → J → ℕ} {P : R → K → ℕ}

def pairs (x : I × Bool → ℕ) := together id x

lemma Layer.disjoint (next : Layer true b X Z) (bp : 0 ≤ b)
    (e : I → J) (inj : Function.Injective e)
    (φ : (I → ℕ) → ℝ) (nn : ∀ z, 0 ≤ φ z) (pos : 0 ≤ B)
    (cmp : ∀ g : I × Bool → A, Function.Injective g →
      (𝔼 x, φ (pairs (X x ∘ g))) ≤ B) :
    (𝔼 t, φ (Z t ∘ e)) ≤ b^Fintype.card I * B := by
  apply (next I e inj φ nn).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply avg_le
  intro p
  unfold guarded
  split
  next good => exact cmp p (good rfl)
  exact pos

theorem Sparse.finish (old : Sparse n w c Y X) (first : Layer true a X P)
    (last : Layer true b P Z) (cp : 0 ≤ c) (ap : 0 ≤ a) (bp : 0 ≤ b)
    (arity : 4*Fintype.card I ≤ n) (e : I → J) (inj : Function.Injective e)
    (φ : (I → ℕ) → ℝ) (nn : ∀ z, 0 ≤ φ z)
    (test : Resilient Y (fun z : (I × Bool) × Bool → ℕ => φ (pairs (pairs z))) B w) :
    (𝔼 t, φ (Z t ∘ e)) ≤ (b*a^2*c^4)^Fintype.card I * B := by
  have pos := test.positive
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_assoc,mul_assoc]
  apply last.disjoint bp e inj φ nn (by positivity)
  intro g good
  rw [mul_comm 2,←Fintype.card_bool,←Fintype.card_prod]
  apply first.disjoint ap g good (fun x => φ (pairs x)) (fun _ => nn _) (by positivity)
  intro h hi
  have eq : Fintype.card ((I × Bool) × Bool) = 4*Fintype.card I := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
    omega
  rw [←eq]
  exact old _ (by omega) h hi _ _ test

end
end MultiplicationBudget.Pools
