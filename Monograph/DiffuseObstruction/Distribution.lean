module

public import SharpLimits.Main

@[expose] public section
namespace MultiplicationBudget.DiffuseObstruction
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset SharpLimits Specialization
noncomputable section

open scoped BigOperators

variable {A Ω : Type} [Fintype A] [Fintype Ω]

def weightAt (x : A → ℕ) (μ : A → ℝ) (z : ℕ) :=
  ∑ i, if x i = z then μ i else 0

def convolution (x : A → ℕ) (μ : A → ℝ) (L z : ℕ) :=
  ∑ p : Fin L → A, if (∑ i, x (p i)) = z then ∏ i, μ (p i) else 0

structure Probability (μ : A → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ μ a
  mass : ∑ a, μ a = 1

variable [DecidableEq A]

def freq (e : Ω → A) (a : A) := 𝔼 i, if e i = a then (1:ℝ) else 0

omit [Fintype A] in
lemma freq_nonneg (e : Ω → A) (a : A) : 0 ≤ freq e a := by
  rw [freq,Fintype.expect_eq_sum_div_card,sum_boole]
  positivity

lemma push_freq (x : A → ℕ) (e : Ω → A) (z : ℕ) :
    atom (x ∘ e) z = weightAt x (freq e) z := by
  rw [atom,weightAt]
  have id (i : Ω) : (if x (e i) = z then (1:ℝ) else 0) =
      ∑ a : A, if x a=z then (if e i=a then (1:ℝ) else 0) else 0 := by
    rw [Finset.sum_eq_single (e i)]
    · simp
    · intro a _ ne
      simp [Ne.symm ne]
    simp
  simp only [Function.comp_apply,id,Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : x a=z <;> simp [h,freq]

omit [Fintype A] in
lemma freq_power (e : Ω → A) (L : ℕ) (p : Fin L → A) :
    freq (fun q : Fin L → Ω => e ∘ q) p = ∏ i, freq e (p i) := by
  simp only [freq,Fintype.expect_eq_sum_div_card,Finset.prod_div_distrib,Fintype.prod_sum,
    Fintype.prod_ite_zero,prod_const,one_pow,card_univ,Fintype.card_fin,Fintype.card_fun,
    Nat.cast_pow,funext_iff,Function.comp_apply]

theorem push_samples (x : A → ℕ) (e : Ω → A) (L z : ℕ) :
    atom (samples (x ∘ e) L) z = convolution x (freq e) L z := by
  let π := fun q : Fin L → Ω => e ∘ q
  have eq : samples (x ∘ e) L = samples x L ∘ π := rfl
  rw [eq,push_freq]
  unfold weightAt convolution
  simp only [π,freq_power,samples]

end
end MultiplicationBudget.DiffuseObstruction
