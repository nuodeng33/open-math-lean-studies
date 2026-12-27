module

public import FixedXC.Sublinear
public import FixedXC.SlackLift

/-! The inequality-count version of sublinear extension complexity in fixed dimension.
We allow any bounded nonempty set presented by affine equations and `n` inequalities,
so no irredundancy or full-dimensionality assumption is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC Filter Asymptotics

variable {d n : ℕ} {P : Set (Point d)} {S : AffineSubspace ℝ (Point d)}
  {f : Fin n → Point d →ₗ[ℝ] ℝ} {b : Fin n → ℝ}

/-- The uniform fixed-rank threshold applies directly to the number of
inequalities. No bound on, or enumeration of, the vertices is required. -/
theorem bounded_extensions_of_inequalities (d s : ℕ) :
    ∀ n : ℕ, threshold (d+1) s ≤ n →
    ∀ (P : Set (Point d)) (S : AffineSubspace ℝ (Point d))
      (f : Fin n → Point d →ₗ[ℝ] ℝ) (b : Fin n → ℝ),
      P.Nonempty → Bornology.IsBounded P → Presented P S f b →
      ∃ m : ℕ, s * m ≤ n ∧ HasExtendedFormulation P m := by
  intro n hn P S f b hne hb h
  obtain ⟨B, hB⟩ := slack_coordinates P f b
  obtain ⟨m, hm, hw⟩ := fixed_rank (d+1) s n hn P (slacks P f b)
    ⟨fun i x ↦ ((h _).mp x.property).2 i, B, hB⟩
  exact ⟨m, hm, formulation_of_slack_width hne hb h hw⟩

theorem presented_formulation (hne : P.Nonempty) (hb : Bornology.IsBounded P)
    (h : Presented P S f b) : HasExtendedFormulation P n := by
  apply formulation_of_slack_width hne hb h
  refine ⟨fun i k ↦ if i = k then 1 else 0, fun i k ↦ ?_,
    fun x ↦ ⟨fun i ↦ slacks P f b i x, fun i ↦ ((h _).mp x.property).2 i,
      fun i ↦ by simp [ite_mul]⟩⟩
  by_cases hik : i = k <;> simp [hik]

/-- A worst-case function allowing redundant inequalities and arbitrary affine
equations. A presentation with fewer rows can be padded with trivial inequalities. -/
def facetCosts (d n : ℕ) : Set ℕ :=
  {v | ∃ (P : Set (Point d)) (S : AffineSubspace ℝ (Point d))
      (f : Fin n → Point d →ₗ[ℝ] ℝ) (b : Fin n → ℝ),
      P.Nonempty ∧ Bornology.IsBounded P ∧ Presented P S f b ∧ extensionComplexity P = v}

def worstFacets (d n : ℕ) : ℕ := sSup (facetCosts d n)

theorem facetCosts_bdd (d n : ℕ) : BddAbove (facetCosts d n) := by
  refine ⟨n, ?_⟩
  rintro _ ⟨P, S, f, b, hne, hb, h, rfl⟩
  exact extensionComplexity_le (presented_formulation hne hb h)

theorem worstFacets_attained (d n : ℕ) : worstFacets d n ∈ facetCosts d n := by
  apply Nat.sSup_mem _ (facetCosts_bdd d n)
  refine ⟨_, {0}, {0}, 0, 0, Set.singleton_nonempty _, isCompact_singleton.isBounded,
    fun x ↦ ?_, rfl⟩
  simp [AffineSubspace.mem_singleton_iff]

theorem presented_le_worstFacets (hne : P.Nonempty) (hb : Bornology.IsBounded P)
    (h : Presented P S f b) : extensionComplexity P ≤ worstFacets d n :=
  le_csSup (facetCosts_bdd d n) ⟨P, S, f, b, hne, hb, h, rfl⟩

theorem worstFacets_bound (d s n : ℕ) (hn : threshold (d+1) s ≤ n) :
    s * worstFacets d n ≤ n := by
  obtain ⟨P, S, f, b, hne, hb, h, he⟩ := worstFacets_attained d n
  obtain ⟨m, hm, hp⟩ := bounded_extensions_of_inequalities d s n hn P S f b hne hb h
  rw [← he]
  exact (Nat.mul_le_mul_left s (extensionComplexity_le hp)).trans hm

/-- The sublinear conclusion with the inequality count as the independent variable. -/
theorem sublinear_facets (d : ℕ) :
    (fun n ↦ (worstFacets d n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ)) := by
  apply isLittleO_iff_nat_mul_le.mpr
  intro s
  filter_upwards [eventually_ge_atTop (threshold (d+1) s)] with n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast worstFacets_bound d s n hn

end FixedXC
