module

public import StructureCompetition.PencilSelection.ScaledRows

/-!
# The analytic selection hypotheses at the original scale

PENCIL-SELECTION.md §§1–3. Every real position at a nonzero scale
comes from one normalized position. The mark at zero and both
finite end tests refer to the same two input factors.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {D : Chart} {F G : ℝ[X]} {s t : ℝ} {E : Entry}

theorem squareAt.scaled (h : squareAt P F G t E) (hs : s ≠ 0) :
    squareAt (scaledPrefix s P) (dilate s 24 F) (dilate s 20 G) (s^4*t)
      (scaledEntry s 8 E) := by
  obtain ⟨f,hf,he⟩ := h
  have hv := scaled_V hs P (by decide : 12 ≤ 24) _ he
  rw [dilate_sub,dilate_sub,dilate_four,dilate_four,dilate_twelve_square hs,
    dilate_add,dilate_offset (by decide : 20 ≤ 24),dilate_rows hs] at hv
  exact ⟨_,scaled_U hs P (by decide : 8 ≤ 12) _ hf,hv⟩

theorem Realizes.scaled (h : Realizes P F G D) (hs : s ≠ 0) :
    Realizes (scaledPrefix s P) (dilate s 24 F) (dilate s 20 G) (scaledChart s D) := by
  intro v
  obtain ⟨t,rfl⟩ : ∃ t, v=s^4*t := ⟨v/s^4,(mul_div_cancel₀ _ (pow_ne_zero 4 hs)).symm⟩
  rw [scaled_fiber]
  exact (h t).scaled hs

theorem RootPair.distinct {a b : ℝ} (h : RootPair D P a b) : a ≠ b :=
  ne_of_lt (h.lower.2.trans ((by norm_num : (25:ℝ)/100 < 36/100).trans h.upper.1))

theorem RootPair.different_ratio {a b : ℝ} (h : RootPair D P a b) :
    D.j P a/D.alpha P a ≠ D.j P b/D.alpha P b := by
  intro he
  have ht := h.ratio
  unfold separatedRatio at ht
  rw [mul_comm P.h,mul_comm P.h,← div_div,← div_div,he] at ht
  linarith

structure EndTests (P : Prefix) (F G : ℝ[X]) : Prop where
  residue : P.h ≠ 0
  tests : ∃ (D : Chart) (a b : ℝ), Realizes P F G D ∧
    GoodInfinity D P ∧ GoodRoot D P a ∧ GoodRoot D P b ∧ a ≠ b

theorem EndTests.scaled (h : EndTests P F G) (hs : s ≠ 0) :
    EndTests (scaledPrefix s P) (dilate s 24 F) (dilate s 20 G) := by
  obtain ⟨hh,D,a,b,hr,hi,ha,hb,he⟩ := h
  refine ⟨by rw [scaled_residue];exact mul_ne_zero (pow_ne_zero _ hs) hh,
    _,_,_,hr.scaled hs,hi.scaled hs,ha.scaled hs,hb.scaled hs,?_⟩
  exact fun h => he (mul_left_cancel₀ (pow_ne_zero 4 hs) h)

theorem seed_end_tests (z : InBox) : EndTests (seedPrefix z.val) (seedA z.val) (seedG z.val) := by
  obtain ⟨a,b,h⟩ := seed_root_pair z
  exact ⟨(seed_residue z.property).ne,_,a,b,seed_realizes z.property,
    seed_infinity z,h.first.1,h.second.1,h.distinct⟩

end
end StructureCompetition.PencilSelection
