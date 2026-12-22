module

public import StructureCompetition.TranslatedMatrices.Vanishing

/-! Decay beats the squared growth of a test row at exactly the required strict threshold. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {A B : Mat n} {κ : ℝ} {d : ℕ} {x : ℝ → Vec n}

lemma quad_add (A B : Mat n) (y : Vec n) : quad (A+B) y = quad A y + quad B y := by
  rw [quad,pair,add_mulVec,dotProduct_add]
  rfl

lemma Lower.add (ha : Lower A κ) (hb : Lower B κ) : Lower (A+B) κ := by
  obtain ⟨C,hC,hc⟩ := ha
  obtain ⟨D,hD,hd⟩ := hb
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hc,hd] with t h h'
  intro y
  rw [show shift (A+B) t = shift A t + shift B t by simp [shift,mul_add,add_mul],
    quad_add,add_div,neg_add,add_mul]
  exact add_le_add (h y) (h' y)

lemma Lower.zero (n : ℕ) (κ : ℝ) : Lower (0 : Mat n) κ :=
  ⟨0,le_rfl,Eventually.of_forall fun t x => by simp [quad,pair,shift]⟩

theorem Lower.sum {ι : Type*} {As : ι → Mat n} (s : Finset ι) (h : ∀ i ∈ s, Lower (As i) κ) :
    Lower (∑ i ∈ s, As i) κ := by
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma error_factor {t : ℝ} (ht : 0 < t) (d : ℕ) (κ : ℝ) :
    t ^ (-(κ - 2*d)) = (t^d)^2 / t^κ := by
  rw [neg_sub,Real.rpow_sub ht,mul_comm (2:ℝ),Real.rpow_natCast_mul ht.le]
  rw [Real.rpow_two]

theorem Lower.test (ha : Lower A κ) (hk : 2*(d:ℝ) < κ) (hx : Lift d x) :
    ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ t in atTop, r t ≤ quad A (x t) := by
  obtain ⟨C,_,hC⟩ := ha
  obtain ⟨v,b,hv,he⟩ := hx
  let r := fun t : ℝ => -(C*t ^ (-(κ-2*d))) * (v t ⬝ᵥ v t)
  have hc : Continuous (fun u : Vec n => u ⬝ᵥ u) := continuous_id.dotProduct continuous_id
  refine ⟨r,?_,?_⟩
  · have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hk)).const_mul C).neg.mul
      (hc.continuousAt.tendsto.comp hv)
    simpa only [mul_zero,neg_zero,zero_mul,Function.comp_def] using h
  filter_upwards [eventually_gt_atTop (0:ℝ),hC,he] with t ht hh hx'
  rw [hx',quad_scale,quad,← pair_shift]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hh (v t)) (sq_nonneg (t^d)))
  unfold r
  rw [error_factor ht]
  ring

end

end StructureCompetition.TranslatedMatrices
