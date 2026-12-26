module
public import OriginalOuter.WeightedAtom

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory DiscreteFourier OriginalOuter WeightedSinc
open scoped ComplexConjugate
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

/-- A signed independent tuple: precisely the law of the sum of q samples
minus an independent sum of q samples. -/
def symmetricWeight (w : A → ℝ) (q : ℕ) : (Fin q → A) × (Fin q → A) → ℝ :=
  prodWeight (sampleWeight w q) (sampleWeight w q)

def symmetricValue (x : A → ℤ) (q : ℕ) (p : (Fin q → A) × (Fin q → A)) : ℤ :=
  samples x q p.1 - samples x q p.2

lemma symmetric_fourier (w : A → ℝ) (x : A → ℤ) (q : ℕ) (t : ℝ) :
    fourier (symmetricWeight w q) (symmetricValue x q) t =
      ((‖fourier w x t‖^(2*q):ℝ):ℂ) := by
  unfold symmetricWeight symmetricValue
  rw [show (fun p : (Fin q → A) × (Fin q → A) =>
    samples x q p.1-samples x q p.2) =
    (fun p => samples x q p.1+(-samples x q p.2)) by funext p; ring,
    weighted_fourier_add (sampleWeight w q) (sampleWeight w q) (samples x q)
      (fun i => -samples x q i) t,weighted_fourier_neg,WeightedSinc.fourier_samples]
  rw [← square_identity,norm_pow,pow_mul]
  rw [← pow_mul,← pow_mul,Nat.mul_comm]

/-- Exact inversion for the even-power mixed integral, retaining an
arbitrary other finite signed-sum law. -/
lemma mixed_integral_atom (w : A → ℝ) (x : A → ℤ) (q : ℕ)
    (v : B → ℝ) (y : B → ℤ) (r : ℕ) :
    (∫ t in Set.Icc (0:ℝ) 1, ‖fourier w x t‖^(2*q) * ‖fourier v y t‖^(2*r)) =
    OriginalOuter.atom (prodWeight (symmetricWeight w q) (symmetricWeight v r))
      (fun p => symmetricValue x q p.1+symmetricValue y r p.2) 0 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul,← symmetric_fourier,← weighted_fourier_add]
  have H := weighted_inversion (prodWeight (symmetricWeight w q) (symmetricWeight v r))
      (fun p => symmetricValue x q p.1+symmetricValue y r p.2) 0
  simpa only [neg_zero,tone_zero,mul_one] using H

omit [Fintype A] in
lemma tuple_domination (w z : A → ℝ) (C : ℝ) (q : ℕ)
    (hw : ∀ a, 0 ≤ w a) (_hz : ∀ a, 0 ≤ z a)
    (_hC : 0 ≤ C) (hdom : ∀ a, w a ≤ C*z a) (p : Fin q → A) :
    sampleWeight w q p ≤ C^q*sampleWeight z q p := by
  unfold sampleWeight
  calc
    _ ≤ ∏ j, C*z (p j) :=
      Finset.prod_le_prod₀ (fun j _ => hw _) (fun j _ => hdom _)
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

omit [Fintype A] in
lemma symmetric_domination (w z : A → ℝ) (C : ℝ) (q : ℕ)
    (hw : ∀ a, 0 ≤ w a) (hz : ∀ a, 0 ≤ z a)
    (hC : 0 ≤ C) (hdom : ∀ a, w a ≤ C*z a)
    (p : (Fin q → A) × (Fin q → A)) :
    symmetricWeight w q p ≤ C^(2*q)*symmetricWeight z q p := by
  unfold symmetricWeight prodWeight
  calc
    _ ≤ (C^q*sampleWeight z q p.1)*(C^q*sampleWeight z q p.2) :=
      mul_le_mul (tuple_domination w z C q hw hz hC hdom _)
        (tuple_domination w z C q hw hz hC hdom _)
        (sampleWeight_nonneg w q hw _) (mul_nonneg (pow_nonneg hC _) (sampleWeight_nonneg z q hz _))
    _ = _ := by rw [pow_mul]; ring

/-- Rolling-pool rejection comparison is an inequality on the integral,
not a pointwise inequality on characteristic functions. All source laws
are allowed arbitrary real, nonnegative weights on a common finite set.
The other even factor may encode an already combined independent law. -/
theorem integral_domination (w z : A → ℝ) (x : A → ℤ) (q : ℕ)
    (v : B → ℝ) (y : B → ℤ) (r : ℕ) (C : ℝ)
    (hw : ∀ a, 0 ≤ w a) (hz : ∀ a, 0 ≤ z a) (hv : ∀ b, 0 ≤ v b)
    (hC : 0 ≤ C) (hdom : ∀ a, w a ≤ C*z a) :
    (∫ t in Set.Icc (0:ℝ) 1, ‖fourier w x t‖^(2*q)*‖fourier v y t‖^(2*r)) ≤
      C^(2*q)*(∫ t in Set.Icc (0:ℝ) 1, ‖fourier z x t‖^(2*q)*‖fourier v y t‖^(2*r)) := by
  rw [mixed_integral_atom,mixed_integral_atom]
  unfold OriginalOuter.atom
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  split_ifs with he
  · unfold prodWeight
    have hnon : 0 ≤ symmetricWeight v r p.2 := by
      unfold symmetricWeight prodWeight
      exact mul_nonneg (sampleWeight_nonneg v r hv _) (sampleWeight_nonneg v r hv _)
    calc
      _ ≤ (C^(2*q)*symmetricWeight z q p.1)*symmetricWeight v r p.2 :=
        mul_le_mul_of_nonneg_right (symmetric_domination w z C q hw hz hC hdom _) hnon
      _ = _ := by ring
  · simp

end
end MultiplicationBudget.RollingFourier
