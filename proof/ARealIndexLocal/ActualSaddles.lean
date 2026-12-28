module

public import ARealIndexLocal.ActualIndex

@[expose] public section

namespace MultiplicationBudget.ARealIndexLocal
open AQuadric AQuadricParam AResultant.Generic Set Finset
open scoped BigOperators
noncomputable section
variable (d : Input ℝ)

/-- A real stationary point on the constrained quadric surface whose restricted
    2D chart Hessian determinant is strictly negative (a genuine saddle point). -/
def isSaddle (p : ℝ × ℝ × ℝ) : Prop :=
  d.stationary p.1 p.2.1 p.2.2 ∧ d.hessian p.1 p.2.2 < 0

/-- Saddle points on the `sg`-branch (`sg^2 = 1`) in the negative-discriminant regime. -/
def diskSaddleSet (sg : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ diskStationarySet d sg ∧ d.hessian p.1 p.2.2 < 0}

/-- On any finite set of real stationary points under `specialize d actualFullOpen ≠ 0`,
    every point has strictly nonzero restricted Hessian, so the negated sum of
    `hessianSign` is bounded above by the number of strictly negative-Hessian
    (saddle) points. -/
theorem neg_sum_hessianSign_le_saddle_card (hop : specialize d actualFullOpen ≠ 0)
    (s : Finset (ℝ × ℝ × ℝ)) (hs : ∀ p ∈ s, d.stationary p.1 p.2.1 p.2.2) :
    -(∑ p ∈ s, hessianSign d p) ≤ ((s.filter (fun p => d.hessian p.1 p.2.2 < 0)).card : ℤ) := by
  classical
  have hle : ∀ p ∈ s, (if d.hessian p.1 p.2.2 < 0 then (-1 : ℤ) else 0) ≤ hessianSign d p := by
    intro p hp
    have hne : d.hessian p.1 p.2.2 ≠ 0 := (stationary_chart_data d hop p (hs p hp)).2.2
    unfold hessianSign
    by_cases hneg : d.hessian p.1 p.2.2 < 0
    · have hnotpos : ¬ (0 < d.hessian p.1 p.2.2) := not_lt.mpr hneg.le
      simp [hneg, hnotpos]
    · have hpos : 0 < d.hessian p.1 p.2.2 := lt_of_le_of_ne (not_lt.mp hneg) hne.symm
      simp [hneg, hpos]
  have hsum : ∑ p ∈ s, (if d.hessian p.1 p.2.2 < 0 then (-1 : ℤ) else 0) ≤
      ∑ p ∈ s, hessianSign d p := Finset.sum_le_sum hle
  have hfilt : ∑ p ∈ s, (if d.hessian p.1 p.2.2 < 0 then (-1 : ℤ) else 0) =
      -((s.filter (fun p => d.hessian p.1 p.2.2 < 0)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Explicit saddle-point lower bounds directly on the filtered stationary finsets:
    - when `0 < d.disc`, at least 4 real stationary points have strictly negative Hessian;
    - when `d.disc < 0`, each `sg^2 = 1` disk component has at least 1 real stationary
      point with strictly negative Hessian. -/
theorem actual_saddle_card_lower (hop : specialize d actualFullOpen ≠ 0) :
    (0 < d.disc →
      ∃ hfin : {p : ℝ × ℝ × ℝ | d.stationary p.1 p.2.1 p.2.2}.Finite,
        4 ≤ (hfin.toFinset.filter (fun p => d.hessian p.1 p.2.2 < 0)).card) ∧
    (d.disc < 0 → ∀ sg : ℝ, sg ^ 2 = 1 →
      ∃ hfin : (diskStationarySet d sg).Finite,
        1 ≤ (hfin.toFinset.filter (fun p => d.hessian p.1 p.2.2 < 0)).card) := by
  classical
  obtain ⟨Hpos, Hneg⟩ := actual_hessian_indices d hop
  constructor
  · intro hp
    obtain ⟨hf, hs⟩ := Hpos hp
    have H := neg_sum_hessianSign_le_saddle_card d hop hf.toFinset
      (fun p hp => hf.mem_toFinset.mp hp)
    rw [hs] at H
    exact ⟨hf, by omega⟩
  · intro hn sg hsg
    obtain ⟨hf, hs⟩ := Hneg hn sg hsg
    have H := neg_sum_hessianSign_le_saddle_card d hop hf.toFinset
      (fun p hp => (hf.mem_toFinset.mp hp).1)
    rw [hs] at H
    exact ⟨hf, by omega⟩

/-- Standalone saddle-set formulation:
    - when `0 < d.disc`, `{p | d.isSaddle p}` is finite and has cardinality `≥ 4`;
    - when `d.disc < 0`, for each `sg^2 = 1`, `diskSaddleSet d sg` is finite and
      has cardinality `≥ 1`. -/
theorem actual_saddle_set_card_lower (hop : specialize d actualFullOpen ≠ 0) :
    (0 < d.disc →
      ∃ hfin : {p : ℝ × ℝ × ℝ | isSaddle d p}.Finite, 4 ≤ hfin.toFinset.card) ∧
    (d.disc < 0 → ∀ sg : ℝ, sg ^ 2 = 1 →
      ∃ hfin : (diskSaddleSet d sg).Finite, 1 ≤ hfin.toFinset.card) := by
  classical
  obtain ⟨Hpos, Hneg⟩ := actual_saddle_card_lower d hop
  constructor
  · intro hp
    obtain ⟨hf, hcard⟩ := Hpos hp
    have hsub : {p : ℝ × ℝ × ℝ | isSaddle d p}.Finite :=
      hf.subset (fun p hp => hp.1)
    have heq : hf.toFinset.filter (fun p => d.hessian p.1 p.2.2 < 0) = hsub.toFinset := by
      ext p
      simp [isSaddle]
    rw [heq] at hcard
    exact ⟨hsub, hcard⟩
  · intro hn sg hsg
    obtain ⟨hf, hcard⟩ := Hneg hn sg hsg
    have hsub : (diskSaddleSet d sg).Finite :=
      hf.subset (fun p hp => hp.1)
    have heq : hf.toFinset.filter (fun p => d.hessian p.1 p.2.2 < 0) = hsub.toFinset := by
      ext p
      simp [diskSaddleSet]
    rw [heq] at hcard
    exact ⟨hsub, hcard⟩

end
end MultiplicationBudget.ARealIndexLocal
