module

public import Fourteen.MenuRelabel
public import Fourteen.ThirteenAffineVertices
public import Fourteen.ThirteenSolution

/-!
# Exact Chapter 7 menu values for the two support tables

For each size the two fixed strategies are two labellings of a single full-dimensional
polytope over every real subfield. Exchanging Z with C and B with E carries the omitted
mask ZBFUW to CEFUW. Without this switch, exact coverage forces the field to contain
the square root of five.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen.Menu

open StructureCompetition

/-- Both lists put Z, C, B, E in positions 2, 5, 4, 7 respectively. -/
def swaps (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) :=
  (Equiv.swap 2 5).trans (Equiv.swap 4 7)

abbrev targets14 := targets Fourteen.Transfer.table
abbrev targets13 := targets Thirteen.Transfer.table

/-- On the fourteen-point list, use row 19 after relabelling to recover row 16. -/
def labels14 : Relabeling Fourteen.Transfer.table where
  p := AffineRepair.point
  σ := swaps 14
  over := AffineRepair.point_mem
  genuine := AffineRepair.vertex_set.1
  card := AffineRepair.vertex_set.2
  moved := by decide
  covers := relabel_cover Fourteen.Transfer.table _ AffineRepair.form (swaps 14)
    16 19 (by decide) (by decide) AffineRepair.other

/-- On the thirteen-point list, use row 5 after relabelling to recover row 3. -/
def labels13 : Relabeling Thirteen.Transfer.table where
  p := Thirteen.AffineRepair.point
  σ := swaps 13
  over := Thirteen.AffineRepair.point_mem
  genuine := Thirteen.AffineRepair.vertex_set.1
  card := Thirteen.AffineRepair.vertex_set.2
  moved := by decide
  covers := relabel_cover Thirteen.Transfer.table _ Thirteen.AffineRepair.form (swaps 13)
    3 5 (by decide) (by decide) Thirteen.AffineRepair.other

private lemma homogeneous_mem {n : ℕ} {K : Subfield ℝ} {p : Fin n → Point}
    (hp : ∀ i k, p i k ∈ K) (i k) : (hom ∘ p) i k ∈ K :=
  Fin.cases K.one_mem (fun j ↦ hp i j) k

/-- This equivalence quantifies over every labelled list, including lists outside
convex position. The witnessing forms may have arbitrary real coefficients. -/
theorem single14_iff (K : Subfield ℝ) :
    (∃ p, targets14 ⊆ strategy 14 K p) ↔ Real.sqrt 5 ∈ K := by
  rw [targets14, single_cover_iff]
  constructor
  · rintro ⟨p, L, h, hp⟩
    have hpat : Fourteen.Pattern (hom ∘ p) L := h
    have hx := ratio_mem K _ _ hpat (homogeneous_mem hp)
    rw [← forced_value hpat, two_mul]
    exact K.add_mem (K.add_mem hx hx) K.one_mem
  · intro hk
    obtain ⟨p, L, h, hp⟩ := Fourteen.field_model
    exact ⟨p, L, h, hp K hk⟩

theorem single13_iff (K : Subfield ℝ) :
    (∃ p, targets13 ⊆ strategy 13 K p) ↔ Real.sqrt 5 ∈ K := by
  rw [targets13, single_cover_iff]
  constructor
  · rintro ⟨p, L, h, hp⟩
    have hpat : Thirteen.Pattern (hom ∘ p) L := h
    exact Thirteen.field_of_points hpat K (homogeneous_mem hp)
  · intro hk
    obtain ⟨p, L, h, hp⟩ := Thirteen.field_model
    exact ⟨p, L, h, hp K hk⟩

theorem value_of_mem {K : Subfield ℝ} (h : Real.sqrt 5 ∈ K) : value K = 0 := by
  rw [value, ite_eq_left h]

theorem value_of_notMem {K : Subfield ℝ} (h : Real.sqrt 5 ∉ K) : value K = 1 := by
  rw [value, ite_eq_right h]

/-- The fixed error and intrinsic advantage are zero over fields containing `√5` and
one over every other real subfield. Two strategies already give zero error. -/
theorem scores14 (K : Subfield ℝ) :
    W (strategy 14 K) targets14 1 = value K ∧
    W (strategy 14 K) targets14 2 = 0 ∧
    W_inf (strategy 14 K) targets14 = 0 ∧
    Gamma (strategy 14 K) targets14 = value K :=
  exact_scores labels14 K (single14_iff K)

theorem scores13 (K : Subfield ℝ) :
    W (strategy 13 K) targets13 1 = value K ∧
    W (strategy 13 K) targets13 2 = 0 ∧
    W_inf (strategy 13 K) targets13 = 0 ∧
    Gamma (strategy 13 K) targets13 = value K :=
  exact_scores labels13 K (single13_iff K)

end Fourteen.Menu
