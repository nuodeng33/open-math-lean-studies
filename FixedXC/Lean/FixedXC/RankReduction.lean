module

public import FixedXC.Economy
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The ordinary matrix rank and the inner dimension in the width estimates. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC

open Matrix Module
variable {n r : ℕ}

/-- Coordinates on the entire column span, with zero padding permitted. -/
theorem rank_coordinates {J : Type} (A : Matrix (Fin n) J ℝ) (hr : A.rank ≤ r) :
    ∃ P : Fin n → Fin r → ℝ, ∀ x ∈ Submodule.span ℝ (Set.range A.col),
      ∃ c : Fin r → ℝ, ∀ i, x i = ∑ a, P i a * c a := by
  let V := Submodule.span ℝ (Set.range A.col)
  have hdim : finrank ℝ V ≤ finrank ℝ (Fin r → ℝ) := by
    simpa [V] using hr
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let B := LinearMap.toMatrix' (V.subtype.comp g)
  refine ⟨B, fun x hx ↦ ⟨f ⟨x, hx⟩, ?_⟩⟩
  have he : B *ᵥ f ⟨x, hx⟩ = x := by
    unfold B
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, ← LinearMap.comp_apply g f, hg]
    rfl
  exact fun i ↦ (congrFun he i).symm

/-- An ordinary factorization of the indicated inner dimension, with either sign. -/
theorem factor_of_rank_le {J : Type} (A : Matrix (Fin n) J ℝ) (hr : A.rank ≤ r) :
    ∃ P : Fin n → Fin r → ℝ, ∀ j, ∃ c : Fin r → ℝ, ∀ i, A i j = ∑ a, P i a * c a := by
  obtain ⟨P, hP⟩ := rank_coordinates A hr
  exact ⟨P, fun j ↦ hP (A.col j) (Submodule.subset_span (Set.mem_range_self j))⟩

/-- Full column rank yields a nonzero maximal minor even with its row indices sorted. -/
theorem ordered_minor_of_full_rank (P : Fin n → Fin r → ℝ) (h : (Matrix.of P).rank = r) :
    ∃ e : Fin r ↪o Fin n, (Matrix.of (P ∘ e)).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hb, hc⟩ := exists_linearIndependent' ℝ P
  let _ := Fintype.ofInjective a ha
  have hk : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hc, hb]
    exact (Matrix.finrank_span_range_row (Matrix.of P)).trans h
  let T := Finset.univ.image a
  have ht : T.card = r := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, hk]
  let e := T.orderEmbOfFin ht
  have hh (i : Fin r) : ∃ t, a t = e i := by
    obtain ⟨t, _, he⟩ := Finset.mem_image.mp (T.orderEmbOfFin_mem ht i)
    exact ⟨t, he⟩
  choose t ht' using hh
  have hi : Function.Injective t := fun i j hij ↦
    e.injective ((ht' i).symm.trans ((congrArg a hij).trans (ht' j)))
  have hl : LinearIndependent ℝ (Matrix.of (P ∘ e)).row := by
    change LinearIndependent ℝ (P ∘ e)
    have he : (P ∘ a) ∘ t = P ∘ e := by ext i j; simp [ht']
    rw [← he]
    exact hc.comp t hi
  exact ⟨e, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hl)).ne_zero⟩

/-- If the homogeneous sample has no nonzero maximal minor, all its tests factor
through strictly fewer coordinates. -/
theorem drop_rank (hr : 0 < r) (P : Fin n → Fin r → ℝ)
    (hz : ∀ e : Fin r ↪o Fin n, (Matrix.of (P ∘ e)).det = 0) :
    ∃ Q : Fin n → Fin (r-1) → ℝ, ∀ c : Fin r → ℝ, ∃ b : Fin (r-1) → ℝ,
      ∀ i, (∑ a, P i a * c a) = ∑ a, Q i a * b a := by
  have hlt : (Matrix.of P).rank < r := by
    refine lt_of_le_of_ne (Matrix.rank_le_width _) fun he ↦ ?_
    obtain ⟨e, h⟩ := ordered_minor_of_full_rank P he
    exact h (hz e)
  obtain ⟨Q, hQ⟩ := rank_coordinates (Matrix.of P) (show (Matrix.of P).rank ≤ r-1 by omega)
  refine ⟨Q, fun c ↦ hQ ((Matrix.of P) *ᵥ c) ?_⟩
  rw [← Matrix.range_mulVecLin]
  exact ⟨c, rfl⟩

/-- The uniform width estimate for nonnegative matrices of bounded ordinary rank.
The indexing type of the columns need not be finite. -/
theorem Economy.matrix (h : Economy r) (s : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (J : Type) (A : Matrix (Fin n) J ℝ),
      (∀ i j, 0 ≤ A i j) → A.rank ≤ r →
      ∃ m : ℕ, s * m ≤ n ∧ PolygonXC.Width A m := by
  obtain ⟨N, hN⟩ := h s
  refine ⟨N, fun n hn J A hnn hr ↦ ?_⟩
  obtain ⟨P, hP⟩ := factor_of_rank_le A hr
  exact hN n hn J P A hnn hP

/-- The same conclusion as an equality of a matrix with a nonnegative product. -/
theorem Economy.factor (h : Economy r) (s : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (J : Type) (A : Matrix (Fin n) J ℝ),
      (∀ i j, 0 ≤ A i j) → A.rank ≤ r →
      ∃ m : ℕ, s * m ≤ n ∧ ∃ (U : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) J ℝ),
        (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧ A = U * V := by
  obtain ⟨N, hN⟩ := h.matrix s
  refine ⟨N, fun n hn J A hnn hr ↦ ?_⟩
  obtain ⟨m, hm, U, hU, hV⟩ := hN n hn J A hnn hr
  choose V hv he using hV
  exact ⟨m, hm, Matrix.of U, Matrix.of (fun k j ↦ V j k), hU,
    fun k j ↦ hv j k, Matrix.ext fun i j ↦ he j i⟩

end FixedXC
