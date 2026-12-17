module

public import MAISO2RationalArc

@[expose] public section

/-! Insert the rational arc into the normalized regret constraints.
The whole θ-class is controlled by a single repeated identity query. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


variable {u z w : ℝ}

def slack (u : ℝ) := min (min (u/8) (u^2/2)) (min (u^5/512) (1/12))

theorem arc_controls (hu : 0 < u) (hu' : u ≤ 1/3) (hz : z ∈ Icc (0:ℝ) 1)
    (hw : |w-arc u z| ≤ slack u*(z-u)^2)
    (ht : |t| ≤ 1+u) (hl : -(1+z)*t ≤ 1-u^2) (hr : (1-z)*t ≤ 1-u^2) :
    |t-w| ≤ 1 := by
  obtain ⟨⟨h1,h2⟩,h3,_⟩ :=
    (show (slack u ≤ u/8 ∧ slack u ≤ u^2/2) ∧ slack u ≤ u^5/512 ∧ slack u ≤ 1/12 by
      simpa only [slack,le_min_iff] using le_refl (slack u))
  obtain ⟨ha,hb⟩ := abs_le.mp hw
  rw [abs_le]
  constructor
  · have h4 := hb.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg (z-u)))
    have hx : (1+z)*(w-arc u z) ≤ 2*(u/8*(z-u)^2) :=
      (mul_le_mul_of_nonneg_left h4 (by linarith [hz.1])).trans
        (mul_le_mul_of_nonneg_right (by linarith [hz.2]) (by positivity))
    apply le_of_mul_le_mul_left _ (show 0 < 1+z by linarith [hz.1])
    linarith only [hl,hx,arc_ceiling hu hu' hz]
  · rcases lt_or_ge z u with h|h
    · have h4 := (show arc u z-w ≤ slack u*(z-u)^2 by linarith only [ha]).trans
        (mul_le_mul_of_nonneg_right h2 (sq_nonneg (z-u)))
      have hx : (1-z)*(arc u z-w) ≤ u^2/2*(z-u)^2 :=
        (mul_le_mul_of_nonneg_left h4 (by linarith [hz.2])).trans
          (mul_le_of_le_one_left (by positivity) (by linarith [hz.1]))
      apply le_of_mul_le_mul_left _ (show 0 < 1-z by linarith)
      linarith only [hr,hx,arc_inner hu hu' ⟨hz.1,h.le⟩]
    · linarith only [ha,arc_outer hu hu' ⟨h,hz.2⟩,(abs_le.mp ht).2,
        mul_le_mul_of_nonneg_right h3 (sq_nonneg (z-u))]

def middle_output (u : ℝ) (v : Batch) (F : ℝ → ℝ) :=
  (∀ z, |F z| ≤ 1/2) ∧ ∀ z, |z| ≤ 1 → ∀ t, |t| ≤ 1+u →
    -(1+z)*t ≤ 1-u^2 → (1-z)*t ≤ 1-u^2 → |t-runMean v F z| ≤ 1

theorem arc_estimator (hu : 0 < u) (hu' : u ≤ 1/3) :
    ∀ᶠ v in bulk, ∃ F : ℝ → ℝ, middle_output u v F := by
  have hp : 0 < slack u := by unfold slack;positivity
  filter_upwards [contact_fit (arc_smooth hu) (arc_bounded hu hu')
    (by rw [abs_of_pos hu];linarith) hu hp] with v hv
  obtain ⟨F,h1,h2,h3⟩ := hv
  refine ⟨F,fun z => (h1 z).trans ?_,?_⟩
  · have he : slack u ≤ 1/12 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  intro z hz t ht hl hr
  rcases le_total 0 z with h|h
  · exact arc_controls hu hu' ⟨h,(abs_le.mp hz).2⟩ (h2 z hz) ht hl hr
  · have hv := arc_controls hu hu' (z:=-z) ⟨by linarith,by linarith [(abs_le.mp hz).1]⟩
      (h2 (-z) (by rwa [abs_neg])) (t:=-t) (by rwa [abs_neg]) (by linarith) (by linarith)
    rw [h3 (arc_odd u) z,neg_sub_neg,abs_sub_comm] at hv
    exact hv

#print axioms arc_estimator

end
end MAIS.O2.Scalar
