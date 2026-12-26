module

public import PolygonXC.LowerField
public import PolygonXC.LowerProjection
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fin.VecNotation

/-!
# A square-root lower bound for nonnegative width

For a nonnegative representation of a squared-distance matrix, augment each row by the
coordinates `1, t, t²`. A coordinatewise retraction onto a small field preserves their
span. The diagonal zero of a column forces each of its nonnegative summands to vanish
separately. This remains true after applying the retraction to the row alone, leaving a
monic quadratic for the corresponding parameter over the small field.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC

namespace Lower

open Polynomial

private lemma algebraic_of_quadratic (K : IntermediateField ℚ ℝ) {x a b : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (h : x ^ 2 + a * x + b = 0) : IsAlgebraic K x := by
  let u : K := ⟨a, ha⟩
  let v : K := ⟨b, hb⟩
  refine ⟨X ^ 2 + C u * X + C v, ?_, ?_⟩
  · intro he
    have h₂ := congrArg (fun f : K[X] ↦ f.coeff 2) he
    simp [coeff_X_pow] at h₂
  · rw [map_add, map_add, map_pow, map_mul, aeval_X, aeval_C, aeval_C]
    exact h

variable {n r : ℕ}

private def aug (x : ℝ) (u : Fin r → ℝ) : Fin 3 ⊕ Fin r → ℝ :=
  Sum.elim ![1, x, x ^ 2] u

/-- The equation furnished by a column holds on the entire span of the augmented rows. -/
private lemma column_equation {t : Fin n → ℝ} {U : Fin n → Fin r → ℝ}
    (x : ℝ) (c : Fin r → ℝ) (hc : ∀ i, (t i - x) ^ 2 = ∑ k, U i k * c k)
    {z : Fin 3 ⊕ Fin r → ℝ}
    (hz : z ∈ Submodule.span ℝ (Set.range (fun i ↦ aug (t i) (U i)))) :
    z (.inl 2) - 2 * x * z (.inl 1) + x ^ 2 * z (.inl 0) =
      ∑ k, z (.inr k) * c k := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    change (t i) ^ 2 - 2 * x * t i + x ^ 2 * 1 = ∑ k, U i k * c k
    rw [← hc]
    ring
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hu, ← hv]
    ring
  | smul a v _ hv =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← hv]
    ring

/-- Zero diagonal entries impose vanishing even after changing the nonzero coordinates
of a row. This is the step that uses nonnegativity of both factors. -/
private lemma diagonal_zero {u c : Fin r → ℝ} (hu : ∀ k, 0 ≤ u k) (hc : ∀ k, 0 ≤ c k)
    (h : ∑ k, u k * c k = 0) {T : ℝ → ℝ} (hT : T 0 = 0) :
    ∑ k, T (u k) * c k = 0 := by
  have hz := (Fintype.sum_eq_zero_iff_of_nonneg (fun k ↦ mul_nonneg (hu k) (hc k))).mp h
  refine Finset.sum_eq_zero (fun k _ ↦ ?_)
  have he : u k * c k = 0 := congrFun hz k
  rcases mul_eq_zero.mp he with h₁ | h₂
  · rw [h₁, hT, zero_mul]
  · rw [h₂, mul_zero]

theorem distance_algebraic (t : Fin n → ℝ)
    (h : Width (fun i j ↦ (t i - t j) ^ 2) r) :
    ∃ (m : ℕ) (g : Fin m → ℝ), 4 * m ≤ (r + 3) ^ 2 ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range g)) (t i) := by
  obtain ⟨U, hU, hcol⟩ := h
  let S := Submodule.span ℝ (Set.range (fun i ↦ aug (t i) (U i)))
  obtain ⟨m, g, T, hm, h₀, h₁, hmem, hS⟩ := subspace_retraction S
  have hm' : 4 * m ≤ (r + 3) ^ 2 := by
    simpa only [Fintype.card_sum, Fintype.card_fin, Nat.add_comm 3] using hm
  refine ⟨m, g, hm', fun i ↦ ?_⟩
  obtain ⟨c, hc, hrep⟩ := hcol i
  have hdiag : ∑ k, U i k * c k = 0 := by simpa using (hrep i).symm
  have hz := diagonal_zero (hU i) hc hdiag h₀
  have hrow : aug (t i) (U i) ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have he := column_equation (t := t) (U := U) (t i) c hrep (hS _ hrow)
  change T ((t i) ^ 2) - 2 * t i * T (t i) + (t i) ^ 2 * T 1 =
    ∑ k, T (U i k) * c k at he
  rw [h₁, hz] at he
  let K := IntermediateField.adjoin ℚ (Set.range g)
  have ha : -2 * T (t i) ∈ K := K.mul_mem (K.neg_mem (by norm_num)) (hmem _)
  exact algebraic_of_quadratic K ha (hmem ((t i) ^ 2)) (by linarith only [he])

end Lower

/-- Algebraically independent real parameters force square-root nonnegative width for
the matrix of their squared pairwise distances. -/
theorem distance_lower_four {n r : ℕ} (t : Fin n → ℝ) (hi : AlgebraicIndependent ℚ t)
    (h : Width (fun i j ↦ (t i - t j) ^ 2) r) : 4 * n ≤ (r + 3) ^ 2 := by
  obtain ⟨m, g, hm, hg⟩ := Lower.distance_algebraic t h
  have hnm : n ≤ m := by simpa using Lower.card_le_generators hi g hg
  exact (Nat.mul_le_mul_left 4 hnm).trans hm

/-- A weaker form without the factor four. -/
theorem distance_lower {n r : ℕ} (t : Fin n → ℝ) (hi : AlgebraicIndependent ℚ t)
    (h : Width (fun i j ↦ (t i - t j) ^ 2) r) : n ≤ (r + 3) ^ 2 := by
  have := distance_lower_four t hi h
  omega

end PolygonXC
