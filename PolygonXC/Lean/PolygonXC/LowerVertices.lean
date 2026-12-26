module

public import PolygonXC.GlobalDefs
public import PolygonXC.LowerProjection
public import Mathlib.Analysis.Convex.Extreme

/-!
# A field of definition for the vertices of a planar extension

Use homogeneous coordinates consisting of two projected coordinates, a constant and the
slacks of the inequalities. Applying a scalar retraction that preserves the projected
subspace gives a displacement vanishing at every tight inequality. Both signs of a small
multiple of this displacement remain feasible. At an extreme point the projected
displacement must therefore be zero.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped EuclideanGeometry Matrix
open PolygonExtensionComplexity

namespace PolygonXC.Lower

variable {m : ℕ} {P : Set ℝ²}

private abbrev Coordinates (m : ℕ) := Fin 2 ⊕ Option (Fin m)

private def project : (Coordinates m → ℝ) →ₗ[ℝ] ℝ² where
  toFun z := WithLp.toLp 2 (fun i ↦ z (.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Eliminate the extension variables, retaining the projected point, a homogenizing
coordinate, and one slack per inequality. The equations consume no extra coordinates. -/
private lemma slack_space (hf : HasExtendedFormulation P m) :
    ∃ S : Submodule ℝ (Coordinates m → ℝ), ∀ x, x ∈ P ↔
      ∃ z ∈ S, z (.inr none) = 1 ∧ (∀ j, 0 ≤ z (.inr (some j))) ∧ project z = x := by
  obtain ⟨d, k, A, b, E, c, π, _, _, him⟩ := hf
  let S : Submodule ℝ (Coordinates m → ℝ) :=
    { carrier := {z | ∃ u, E *ᵥ u = z (.inr none) • c ∧ project z = π u ∧
        ∀ j, z (.inr (some j)) = z (.inr none) * b j - (A *ᵥ u) j}
      zero_mem' := by
        refine ⟨0, ?_, ?_, ?_⟩ <;> simp
      add_mem' := by
        rintro z w ⟨u, he, hp, ha⟩ ⟨v, he', hp', ha'⟩
        refine ⟨u + v, ?_, ?_, fun j ↦ ?_⟩
        · rw [Matrix.mulVec_add, he, he', Pi.add_apply, add_smul]
        · rw [map_add, map_add, hp, hp']
        · rw [Pi.add_apply, ha, ha', Pi.add_apply, Matrix.mulVec_add, Pi.add_apply]
          ring
      smul_mem' := by
        rintro a z ⟨u, he, hp, ha⟩
        refine ⟨a • u, ?_, ?_, fun j ↦ ?_⟩
        · rw [Matrix.mulVec_smul, he, Pi.smul_apply, smul_eq_mul, mul_smul]
        · rw [map_smul, map_smul, hp]
        · simp only [Pi.smul_apply, smul_eq_mul, ha, Matrix.mulVec_smul]
          ring }
  refine ⟨S, fun x ↦ ?_⟩
  rw [← him]
  constructor
  · rintro ⟨u, ⟨ha, he⟩, rfl⟩
    let z : Coordinates m → ℝ := Sum.elim (fun i ↦ π u i)
      (fun j ↦ j.elim 1 (fun k ↦ b k - (A *ᵥ u) k))
    have hz : z (.inr none) = 1 := rfl
    refine ⟨z, ⟨u, ?_, rfl, fun j ↦ ?_⟩, hz, fun j ↦ sub_nonneg.mpr (ha j), rfl⟩
    · rw [hz, one_smul, he]
    · rw [hz, one_mul]
      rfl
  · rintro ⟨z, ⟨u, he, hp, ha⟩, hz, hnn, rfl⟩
    refine ⟨u, ⟨fun j ↦ ?_, ?_⟩, hp.symm⟩
    · have h := hnn j
      rw [ha, hz, one_mul] at h
      exact sub_nonneg.mp h
    · rw [he, hz, one_smul]

/-- Every finite nonnegative vector admits a two-sided perturbation in any direction
vanishing on its zero coordinates. -/
private lemma two_sided_step (u v : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, u i = 0 → v i = 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ i, 0 ≤ u i + e * v i ∧ 0 ≤ u i - e * v i := by
  let B := ∑ i, |v i| / u i
  have hn (i : Fin m) : 0 ≤ |v i| / u i := div_nonneg (abs_nonneg _) (hu i)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ ↦ hn i)
  have hp := add_pos_of_nonneg_of_pos hB zero_lt_one
  refine ⟨(B + 1)⁻¹, inv_pos.mpr hp, fun i ↦ ?_⟩
  have hh : |(B + 1)⁻¹ * v i| ≤ u i := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
    rcases (hu i).eq_or_lt with hi | hi
    · rw [hv i hi.symm, ← hi, abs_zero, mul_zero]
    · have hsingle : |v i| / u i ≤ B :=
        Finset.single_le_sum (fun j _ ↦ hn j) (Finset.mem_univ i)
      exact (div_le_iff₀ hi).mp (hsingle.trans (le_add_of_nonneg_right zero_le_one))
  exact ⟨by linarith only [(abs_le.mp hh).1], sub_nonneg.mpr (abs_le.mp hh).2⟩

/-- One small field contains both coordinates of every extreme point simultaneously. -/
theorem vertex_field (hc : Convex ℝ P) (hf : HasExtendedFormulation P m) :
    ∃ (k : ℕ) (g : Fin k → ℝ), 4 * k ≤ (m + 3) ^ 2 ∧
      ∀ x ∈ P.extremePoints ℝ, ∀ j, x j ∈ IntermediateField.adjoin ℚ (Set.range g) := by
  obtain ⟨S, hS⟩ := slack_space hf
  obtain ⟨k, g, T, hk, h₀, h₁, hmem, hT⟩ := subspace_retraction S
  have he : Fintype.card (Coordinates m) = m + 3 := by
    simp only [Coordinates, Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    omega
  rw [he] at hk
  refine ⟨k, g, hk, fun x hx ↦ ?_⟩
  obtain ⟨hxp, hext⟩ := hc.mem_extremePoints_iff_forall_add_sub.mp hx
  obtain ⟨z, hz, hz₀, hnn, hproj⟩ := (hS x).mp hxp
  let w := (fun i ↦ T (z i)) - z
  have hw : w ∈ S := S.sub_mem (hT z hz) hz
  have hw₀ : w (.inr none) = 0 := by simp [w, hz₀, h₁]
  have hv (j : Fin m) (h : z (.inr (some j)) = 0) : w (.inr (some j)) = 0 := by
    simp [w, h, h₀]
  obtain ⟨e, he, hstep⟩ := two_sided_step _ _ hnn hv
  have hplus : x + e • project w ∈ P := by
    refine (hS _).mpr ⟨z + e • w, S.add_mem hz (S.smul_mem _ hw), ?_,
      fun j ↦ (hstep j).1, ?_⟩
    · simp [hz₀, hw₀]
    · rw [map_add, map_smul, hproj]
  have hminus : x - e • project w ∈ P := by
    refine (hS _).mpr ⟨z - e • w, S.sub_mem hz (S.smul_mem _ hw), ?_,
      fun j ↦ (hstep j).2, ?_⟩
    · simp [hz₀, hw₀]
    · rw [map_sub, map_smul, hproj]
  have hwz := (smul_eq_zero.mp (hext _ hplus hminus)).resolve_left he.ne'
  have hfix : project (fun i ↦ T (z i)) = x := by
    rw [← hproj, ← sub_eq_zero, ← map_sub]
    exact hwz
  rw [← hfix]
  exact fun j ↦ hmem (z (.inl j))

end PolygonXC.Lower
