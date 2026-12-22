module

public import StructureCompetition.TranslatedMatrices.RightInverse

/-! Adjusting a polynomial vanishing at the pivots to kill the whole space exactly. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {W : Space n} {d : ℕ} {p : Vec n}

theorem lift_vanishing (hp : p ∈ bands n d) (hk : finrank ℝ W - 1 ≤ d)
    (hz : ∀ i : Index W, p i.val = 0) :
    ∃ q : ℝ → Vec n, Tendsto q atTop (𝓝 p) ∧
      Lift d (fun t => stretch t (q t)) ∧
      ∀ᶠ t in atTop, Perp W (stretch t (q t)) := by
  let r := fun (t : ℝ) (i : Index W) => normalized t i p
  have hr : Tendsto r atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hh := normalized_limit i p
    rw [hz] at hh
    exact hh
  obtain ⟨c,hc,hc',he⟩ := right_inverse hr
  rw [blend_zero] at hc
  refine ⟨fun t => p - c t,?_,?_,?_⟩
  · simpa only [sub_zero] using (tendsto_const_nhds (x := p)).sub hc
  · simp only [map_sub]
    exact (lift_poly hp).sub (hc'.raise hk)
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with t ht ht'
  apply perp_iff.mpr
  intro i
  rw [map_sub,sub_dotProduct,sub_eq_zero]
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ ht'.ne')) (ht i).symm

end

end StructureCompetition.TranslatedMatrices
