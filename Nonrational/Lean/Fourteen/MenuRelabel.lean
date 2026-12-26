module

public import Fourteen.MenuSupport
public import Mathlib.Analysis.Real.Sqrt

/-!
# Two strategies from one unlabelled polytope

A list realizes every target except possibly one. If the missing mask is a relabelling
of a realized mask, relabelling the list by the same permutation realizes it. Both lists
have the same vertex set and are available over every subfield.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen.Menu

open NonrationalFourPolytopes StructureCompetition

variable {n : ℕ} {F : Type} (C : Transfer.Certificate n F)

/-- Fixed geometric data independent of the field of allowed strategies. -/
structure Relabeling where
  p : Fin n → Point
  σ : Equiv.Perm (Fin n)
  over : ∀ (K : Subfield ℝ) i j, p i j ∈ K
  genuine : IsVertexSet (Transfer.vertices p)
  card : (Transfer.vertices p).card = n
  moved : ∃ i, σ i ≠ i
  covers : targets C ⊆ outputs p ∪ outputs (p ∘ σ)

/-- The same affine form used for row `g` on the first list realizes the omitted
row `d` on the second list. -/
lemma relabel_cover (p : Fin n → Point) (L : F → Form) (σ : Equiv.Perm (Fin n))
    (d g : F) (hne : g ≠ d) (hs : ∀ i, C.incident d i = C.incident g (σ i))
    (ho : ∀ f, f ≠ d → ∀ i,
      if C.incident f i then L f (hom (p i)) = 0 else 0 < L f (hom (p i))) :
    targets C ⊆ outputs p ∪ outputs (p ∘ σ) := by
  rintro _ ⟨f, rfl⟩
  rcases eq_or_ne f d with rfl | h
  · right
    refine (row_mem_iff C _ _).mpr ⟨L g, fun i ↦ ?_⟩
    rw [hs i]
    exact ho g hne (σ i)
  · exact .inl ((row_mem_iff C _ _).mpr ⟨L f, ho f h⟩)

variable {C}

namespace Relabeling

variable (R : Relabeling C)

lemma same_vertices : Transfer.vertices (R.p ∘ R.σ) = Transfer.vertices R.p := by
  apply Finset.coe_injective
  rw [Transfer.coe_vertices, Transfer.coe_vertices, R.σ.surjective.range_comp]

lemma different_lists : R.p ∘ R.σ ≠ R.p := by
  have hinj : Set.InjOn R.p (↑(Finset.univ : Finset (Fin n))) :=
    Finset.injOn_of_card_image_eq (R.card.trans (by simp))
  obtain ⟨i, hi⟩ := R.moved
  exact fun h ↦ hi (hinj (Finset.mem_univ _) (Finset.mem_univ _) (congrFun h i))

/-- Both strategies use precisely the same full-dimensional polytope, with distinct
labellings. This holds simultaneously for all real subfields. -/
theorem witnesses (K : Subfield ℝ) :
    ∃ a b : Config n K, a.val ≠ b.val ∧ b.val = a.val ∘ R.σ ∧
      Transfer.vertices b.val = Transfer.vertices a.val ∧
      IsVertexSet (Transfer.vertices a.val) ∧ (Transfer.vertices a.val).card = n ∧
      targets C ⊆ strategy n K a ∪ strategy n K b := by
  refine ⟨⟨R.p, R.over K⟩, ⟨R.p ∘ R.σ, fun i ↦ R.over K (R.σ i)⟩,
    R.different_lists.symm, rfl, R.same_vertices, R.genuine, R.card, R.covers⟩

variable [Nonempty F]
include R

/-- A two-element menu covers all targets even when the field obstructs every single
strategy. Every budget of at least two therefore has value zero. -/
theorem larger_budgets (K : Subfield ℝ) :
    W_inf (strategy n K) (targets C) = 0 ∧
      ∀ j, 2 ≤ j → W (strategy n K) (targets C) j = 0 := by
  obtain ⟨a, b, _, _, _, _, _, hc⟩ := R.witnesses K
  let _ : Nonempty (Config n K) := ⟨a⟩
  have hs : ∀ u, (strategy n K u).Nonempty := fun u ↦ outputs_nonempty u.val
  have hb : ∀ u, strategy n K u ⊆ binary n := fun u ↦ outputs_binary u.val
  have ht : (targets C).Nonempty := Set.range_nonempty _
  have hcomp := ((finite_binary n).subset (targets_binary C)).isCompact
  obtain ⟨h₂, had⟩ := pair hs hb ht (targets_binary C) ⟨a, b, hc⟩
  refine ⟨had, fun j hj ↦ ?_⟩
  exact ((W_antitone _ hcomp ht (by decide : 1 ≤ (2 : ℕ)) hj).trans_eq h₂).antisymm
    (had.symm.trans_le (W_inf_le_W _ hcomp ht hs ((by decide : 1 ≤ (2 : ℕ)).trans hj)))

end Relabeling

open Classical in
/-- A single field-dependent scalar describes both the fixed error and the advantage. -/
def value (K : Subfield ℝ) : ℝ := if Real.sqrt 5 ∈ K then 0 else 1

theorem exact_scores [Nonempty F] (R : Relabeling C) (K : Subfield ℝ)
    (hf : (∃ p, targets C ⊆ strategy n K p) ↔ Real.sqrt 5 ∈ K) :
    W (strategy n K) (targets C) 1 = value K ∧
    W (strategy n K) (targets C) 2 = 0 ∧
    W_inf (strategy n K) (targets C) = 0 ∧
    Gamma (strategy n K) (targets C) = value K := by
  have hs : ∀ u, (strategy n K u).Nonempty := fun u ↦ outputs_nonempty u.val
  have hb : ∀ u, strategy n K u ⊆ binary n := fun u ↦ outputs_binary u.val
  have ht : (targets C).Nonempty := Set.range_nonempty _
  by_cases h : Real.sqrt 5 ∈ K
  · obtain ⟨h₁, ha, hg⟩ := single hs hb ht (targets_binary C) (hf.mpr h)
    rw [value, ite_eq_left h]
    exact ⟨h₁, (R.larger_budgets K).2 2 le_rfl, ha, hg⟩
  · obtain ⟨a, b, _, _, _, _, _, hc⟩ := R.witnesses K
    have hn : ∀ p, ¬ targets C ⊆ strategy n K p := fun p hp ↦ h (hf.mp ⟨p, hp⟩)
    rw [value, ite_eq_right h]
    exact split hs hb ht (targets_binary C) hn ⟨a, b, hc⟩

end Fourteen.Menu
