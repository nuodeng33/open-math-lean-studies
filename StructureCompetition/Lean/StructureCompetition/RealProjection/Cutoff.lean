module

public import StructureCompetition.RealProjection.RootBounds

/-! A finite test set becomes constant in sign above a common polynomial cutoff. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

open scoped Classical

lemma ray_sign {f : ℝ → ℝ} (hf : Continuous f) {d : ℝ} (hz : ∀ u ≥ d, f u ≠ 0)
    {s t : ℝ} (hs : d ≤ s) (ht : d ≤ t) : SameSign (f s) (f t) := by
  have h : 0 ∉ uIcc (f s) (f t) := by
    intro h0
    obtain ⟨u,hu,he⟩ := intermediate_value_uIcc hf.continuousOn h0
    exact hz u ((le_min hs ht).trans hu.1) he
  rw [mem_uIcc] at h
  unfold SameSign
  grind

def StableAt (S : Finset (PolyRing (ℝ × ℝ))) (ε D : ℝ) :=
  ∀ s ≥ D, ∀ t ≥ D, Agrees S (point (ε,s)) (point (ε,t))

theorem single_cutoff (q : PolyRing (ℝ × ℝ)) :
    ∃ (n : ℕ) (D : ℝ), 1 ≤ D ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ s ≥ D/ε^n, ∀ t ≥ D/ε^n, SameSign (point (ε,s) q) (point (ε,t) q) := by
  obtain ⟨p,hp⟩ := split_polynomial (f := q.val) q.property
  change ∃ (n : ℕ) (D : ℝ), 1 ≤ D ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ s ≥ D/ε^n, ∀ t ≥ D/ε^n, SameSign (q.val (ε,s)) (q.val (ε,t))
  by_cases hz : p = 0
  · refine ⟨0,1,le_rfl,Eventually.of_forall ?_⟩
    intro ε s _ t _
    rw [← hp,← hp,hz]
    simp only [value,Polynomial.map_zero,eval_zero]
    exact SameSign.refl 0
  obtain ⟨n,D,hD,hh⟩ := root_cutoff hz
  refine ⟨n,D,hD,?_⟩
  filter_upwards [hh] with ε he
  intro s hs t ht
  rw [← hp,← hp]
  exact ray_sign (p.map (point ε)).differentiable.continuous he hs ht

lemma larger_cutoff {c d ε : ℝ} {i j : ℕ} (h : 1 ≤ d) (hc : c ≤ d)
    (hij : i ≤ j) (he : 0 < ε ∧ ε ≤ 1) : c/ε^i ≤ d/ε^j :=
  div_le_div₀ (zero_le_one.trans h) hc (pow_pos he.1 _) (pow_le_pow_of_le_one he.1.le he.2 hij)

theorem finite_cutoff (S : Finset (PolyRing (ℝ × ℝ))) :
    ∃ (n : ℕ) (D : ℝ), 1 ≤ D ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, StableAt S ε (D/ε^n) := by
  induction S using Finset.induction with
  | empty =>
    exact ⟨0,1,le_rfl,Eventually.of_forall fun _ _ _ _ _ q hq =>
      (Finset.notMem_empty q hq).elim⟩
  | @insert q S _ ih =>
    obtain ⟨i,c,hc,hq⟩ := single_cutoff q
    obtain ⟨j,d,_,hS⟩ := ih
    have h : 1 ≤ max c d := hc.trans (le_max_left _ _)
    refine ⟨max i j,max c d,h,?_⟩
    filter_upwards [small_positive,hq,hS] with ε he ha hb
    have hl := larger_cutoff h (le_max_left _ _) (le_max_left i j) he
    have hr := larger_cutoff h (le_max_right _ _) (le_max_right i j) he
    intro s hs t ht p hp
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact ha s (hl.trans hs) t (hl.trans ht)
    exact hb s (hr.trans hs) t (hr.trans ht) p hp

end

end StructureCompetition.RealProjection
