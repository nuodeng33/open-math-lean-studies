module

public import FixedXC.Exponent
public import FixedXC.Facets

/-! The matrix, vertex and inequality versions of a uniform power saving. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

open PolygonXC
variable {r d D n : ℕ}

/-- The exponent is strictly below one, independently of the size of the input. -/
theorem exponent_lt_one (D : ℕ) : 1 - 1 / (denom D : ℝ) < 1 := by
  have hp : 0 < denom D := lt_of_lt_of_le (by decide) (denom_ge D)
  exact sub_lt_self _ (by positivity)

theorem exponent_ge_half (D : ℕ) : (1 : ℝ) / 2 ≤ 1 - 1 / (denom D : ℝ) := by
  have h : (2 : ℝ) ≤ denom D := by exact_mod_cast denom_ge D
  have hle := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h
  linarith

/-- The rank bound is on the ordinary real matrix rank. -/
theorem matrix (hu : ∀ k : ℕ, Uniform r (2^k) (D^k)) (hn : 0 < n)
    {J : Type} (A : Matrix (Fin n) J ℝ) (hnn : ∀ i j, 0 ≤ A i j) (hr : A.rank ≤ r) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 1 / (denom D : ℝ)) ∧ Width A m := by
  obtain ⟨P, hP⟩ := factor_of_rank_le A hr
  exact width_bound hu hn A ⟨hnn, P, hP⟩

theorem factor (hu : ∀ k : ℕ, Uniform r (2^k) (D^k)) (hn : 0 < n)
    {J : Type} (A : Matrix (Fin n) J ℝ) (hnn : ∀ i j, 0 ≤ A i j) (hr : A.rank ≤ r) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 1 / (denom D : ℝ)) ∧
      ∃ (U : Matrix (Fin n) (Fin m) ℝ) (V : Matrix (Fin m) J ℝ),
        (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧ A = U * V := by
  obtain ⟨m, hm, U, hU, hV⟩ := matrix hu hn A hnn hr
  choose V hv he using hV
  exact ⟨m, hm, Matrix.of U, Matrix.of (fun k j ↦ V j k), hU,
    fun k j ↦ hv j k, Matrix.ext fun i j ↦ he j i⟩

theorem rank_bound (hu : ∀ k : ℕ, Uniform r (2^k) (D^k)) (hn : 0 < n)
    {J : Type} (A : Matrix (Fin n) J ℝ) (hnn : ∀ i j, 0 ≤ A i j) (hr : A.rank ≤ r) :
    (nonnegativeRank A : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 1 / (denom D : ℝ)) := by
  obtain ⟨_, hm, hw⟩ := matrix hu hn A hnn hr
  exact (Nat.cast_le.mpr (nonnegativeRank_le (A := A) hw)).trans hm

/-- Arbitrary lists of points in fixed dimension. -/
theorem vertices (hu : ∀ k : ℕ, Uniform (d+1) (2^k) (D^k)) (hn : 0 < n)
    (p : Fin n → Point d) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 1 / (denom D : ℝ)) ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) m := by
  obtain ⟨P, hP⟩ := test_coordinates p
  obtain ⟨m, hm, hw⟩ := width_bound hu hn (testColumn p) ⟨fun i j ↦ j.property i, P, hP⟩
  exact ⟨m, hm, formulation_of_test_width hn p hw⟩

/-- Arbitrary bounded nonempty presentations by affine equations and inequalities. -/
theorem facets (hu : ∀ k : ℕ, Uniform (d+1) (2^k) (D^k)) (hn : 0 < n)
    {P : Set (Point d)} {S : AffineSubspace ℝ (Point d)}
    {f : Fin n → Point d →ₗ[ℝ] ℝ} {b : Fin n → ℝ} (hne : P.Nonempty)
    (hb : Bornology.IsBounded P) (hp : Presented P S f b) :
    ∃ m : ℕ, (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 1 / (denom D : ℝ)) ∧
      HasExtendedFormulation P m := by
  obtain ⟨B, hB⟩ := slack_coordinates P f b
  obtain ⟨m, hm, hw⟩ := width_bound hu hn (slacks P f b)
    ⟨fun i x ↦ ((hp _).mp x.property).2 i, B, hB⟩
  exact ⟨m, hm, formulation_of_slack_width hne hb hp hw⟩

theorem worst_vertices (hu : ∀ k : ℕ, Uniform (d+1) (2^k) (D^k)) (hn : 0 < n) :
    (worst d n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 1 / (denom D : ℝ)) := by
  obtain ⟨p, hp⟩ := worst_attained d hn
  obtain ⟨m, hm, hf⟩ := vertices hu hn p
  rw [← hp]
  exact (Nat.cast_le.mpr (extensionComplexity_le hf)).trans hm

theorem worst_facets (hu : ∀ k : ℕ, Uniform (d+1) (2^k) (D^k)) (hn : 0 < n) :
    (worstFacets d n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 1 / (denom D : ℝ)) := by
  obtain ⟨P, S, f, b, hne, hb, hp, he⟩ := worstFacets_attained d n
  obtain ⟨m, hm, hf⟩ := facets hu hn hne hb hp
  rw [← he]
  exact (Nat.cast_le.mpr (extensionComplexity_le hf)).trans hm

theorem worst_matrices (hu : ∀ k : ℕ, Uniform r (2^k) (D^k)) (hn : 0 < n) :
    (worstRank r n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - 1 / (denom D : ℝ)) := by
  obtain ⟨l, A, hnn, hr, he⟩ := worstRank_attained r n
  rw [← he]
  exact rank_bound hu hn A hnn hr

end FixedXC.Power
