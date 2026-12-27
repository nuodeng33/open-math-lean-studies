module

public import StructureCompetition.PencilSelection.EndExistence

/-!
# Every finite shift from two root tests

PENCIL-SELECTION.md §2. The quantifiers do not require a uniform
threshold in the shift. Even a shift equal to one of the two roots
admits actual separated product marks from the other root.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {D : Chart} {P : Prefix} {a τ : ℝ} {F G : ℝ[X]}

theorem GoodRoot.near_pair (h : GoodRoot D P a) (hh : P.h ≠ 0) (hd : a-τ ≠ 0) (R : ℝ)
    {U : Pair → Prop} (hu : ∀ᶠ z in 𝓝 (a,D.endRoot P τ a), U z) :
    ∀ᶠ x in 𝓝 a, 0 < (D.fiber P x).p →
      ∃ b : ℝ, U (x,b) ∧ EndGuard D P τ x b ∧ D.remaining P τ x b = 0 ∧
        R < |x-1/D.other P x b| := by
  have hs := h.endSlope_ne hh hd
  have hr : D.endSlope P τ a * D.endRoot P τ a + D.j P a = 0 := by
    rw [Chart.endRoot,mul_div_cancel₀ _ hs,neg_add_cancel]
  let K : Pair → Prop := fun z => U z ∧ (0 < (D.fiber P z.1).p →
    EndGuard D P τ z.1 z.2 ∧ R < |z.1-1/D.other P z.1 z.2|)
  have ht : ∀ᶠ z in 𝓝 (a,D.endRoot P τ a),
      ContinuousAt (fun u : Pair => D.remaining P τ u.1 u.2) z ∧ K z := by
    filter_upwards [hu,h.neighborhood hd (h.endRoot_ne hh hd) R] with z hz he
    exact ⟨he.1,hz,he.2⟩
  have he := affine_crossing hs hr (h.affine hd) ht
  filter_upwards [he] with x hx hp
  obtain ⟨b,hb,hu,hg⟩ := hx
  exact ⟨b,hu,(hg hp).1,hb,(hg hp).2⟩

theorem GoodRoot.pairs (h : GoodRoot D P a) (hh : P.h ≠ 0) (hd : a-τ ≠ 0) (R : ℝ)
    {U : Pair → Prop} (hu : ∀ᶠ z in 𝓝 (a,D.endRoot P τ a), U z) :
    ∃ x b : ℝ, U (x,b) ∧ EndGuard D P τ x b ∧ D.remaining P τ x b = 0 ∧
      R < |x-1/D.other P x b| := by
  obtain ⟨x,hx,hm⟩ := (h.positive_near.and_eventually (h.near_pair hh hd R hu)).exists
  exact ⟨x,hm hx⟩

theorem GoodRoot.preserve (h : GoodRoot D P a) (hh : P.h ≠ 0) (hd : a-τ ≠ 0)
    (hr : Realizes P F G D) (R : ℝ) :
    ∃ e ∈ P.D, separated P (F+C τ*G) (G+e) R := by
  obtain ⟨x,b,_,hg,hz,he⟩ :=
    h.pairs hh hd (max 0 R) (U := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨e,hm,s,t,ht,hR,h₁,h₂⟩ := hg.complete hh hz hr he (le_max_left _ _)
  exact ⟨e,hm,s,t,ht,(le_max_right _ _).trans_lt hR,h₁,h₂⟩

theorem finite_shifts {a b : ℝ} (hh : P.h ≠ 0) (ha : GoodRoot D P a)
    (hb : GoodRoot D P b) (hne : a ≠ b) (hr : Realizes P F G D) :
    keepsUpper P F G := by
  intro τ R
  by_cases h : a = τ
  · exact hb.preserve hh (sub_ne_zero.mpr (by rwa [← h,ne_comm])) hr R
  exact ha.preserve hh (sub_ne_zero.mpr h) hr R

theorem directions_of_roots {a b : ℝ} (hh : P.h ≠ 0) (ha : GoodRoot D P a)
    (hb : GoodRoot D P b) (hne : a ≠ b) (hr : Realizes P F G D)
    (hl : keepsLower P F G) {v : ℝ[X]} (hv : v ∈ P.V) (b₀ : ℝ) :
    selects P (F+C b₀*G+v) G :=
  restore_directions P (finite_shifts hh ha hb hne hr) hl hv b₀

end
end StructureCompetition.PencilSelection
