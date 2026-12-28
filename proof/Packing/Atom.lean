module

public import Packing.Decay

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset
open scoped BigOperators ComplexConjugate

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {N H u L : ℕ} [NeZero N] {x : ι → ℕ} {y : κ → ℕ} {z : ℕ → ι → ℕ} {M : ℕ → ℕ}

def atom (x : ι → ℕ) (a : ℕ) : ℝ := 𝔼 i, if x i=a then (1:ℝ) else 0

def samples (x : ι → ℕ) (L : ℕ) (p : Fin L → ι) := ∑ j, x (p j)

lemma transform_samples (t : ZMod N) (x : ι → ℕ) (L : ℕ) :
    transform N (samples x L) t = (transform N x t)^L := by
  rw [transform,transform,avg_pow]
  simp only [samples,Finset.prod_pow_eq_pow_sum]

lemma atom_filter (N : ℕ) [NeZero N] (a b : ℕ) :
    (if a=b then (1:ℝ) else 0) ≤ 𝔼 t, (tone N a b t).re := by
  rw [←avg_re,tone_average]
  by_cases eq : a=b
  · simp [eq]
  rw [ite_eq_right eq]
  split <;> simp

theorem atom_bound (N : ℕ) [NeZero N] (x : ι → ℕ) (b : ℕ) :
    atom x b ≤ 𝔼 t, ‖transform N x t‖ := by
  apply (avg_mono fun i => atom_filter N (x i) b).trans
  rw [Finset.expect_comm]
  apply avg_mono
  intro t
  rw [←avg_re]
  apply (Complex.re_le_norm _).trans
  simp only [tone,←Finset.expect_mul,norm_mul,RCLike.norm_conj,unit_power,mul_one,transform]
  exact le_rfl

theorem dispersion [NeZero H] [NeZero u] [Nonempty κ] [Nonempty ι]
    (small : ∀ i, y i ≤ M 0) (inj : Function.Injective y)
    (side : ∀ j < u, ∀ k i, y k ≤ z j i) (sep : Separate H u M (jumps y z))
    (many : factorCost H * u ≤ L) (b : ℕ) :
    atom (samples (trial u y z) L) b ≤
      (3/4:ℝ)^L + 4*((1/(Fintype.card κ:ℝ))*(2/(H:ℝ))^u) := by
  let N := 2*H*M u + 1
  let : NeZero N := ⟨Nat.succ_ne_zero _⟩
  have room : 2*H*M u < N := Nat.lt_succ_self _
  have mean := (cascade sep small inj room).2
  have bound := atom_bound N (samples (trial u y z) L) b
  simp only [transform_samples,norm_pow] at bound
  apply bound.trans
  apply (avg_mono fun t : ZMod N => mixed_pointwise t side many).trans
  rw [Finset.expect_add_distrib,Fintype.expect_const,←Finset.mul_expect,mean]

end
end MultiplicationBudget.Packing
