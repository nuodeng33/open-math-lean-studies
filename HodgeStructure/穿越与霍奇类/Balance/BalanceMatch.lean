import BalanceJoint

namespace JointSlope
open Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}

variable [Nontrivial I]

theorem strictMix (hd : twoLayers E)
    (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    {c : ℝ} (hc : 0 < c)
    (ht : ∀ i j, E i j → t i-t j ≤ 2)
    (hu : ∀ i j, E i j → t i = t j ∨ u i-u j ≤ 1)
    (h₂ : (∑ i, w i*(t i*t i)) = 1)
    (hm : (∑ i, w i*(u i*t i)) = 1/2)
    {i j : I} (he : E i j) (hv : t i=t j) :
    ¬stable E (fun i => w i*(t i+c*u i)) := by
  have hb : twoRow E (fun k => t k+c*u k) t c := by
    intro x y h
    have hx := ht x y h
    refine ⟨hx,?_⟩
    rcases hu _ _ h with ha|ha
    · exact Or.inl (sub_eq_zero.mpr ha)
    right
    linarith [mul_le_mul_of_nonneg_left ha hc.le]
  exact exclude hd hw h1 hc hb (moment w t u c h₂ hm).ge he (by rw [hv]; norm_num)

omit [Nontrivial I] in
theorem covariance (w t r : I → ℝ)
    (h₂ : (∑ i, w i * (t i * t i)) = 1) (hr : (∑ i, w i*(r i*t i)) = 0) :
    (∑ i, w i*((t i/2 + r i)*t i)) = 1/2 := by
  calc
    _ = ∑ i, (w i*(t i*t i)/2 + w i*(r i*t i)) := by
      apply sum_congr rfl; intros; ring
    _ = 1/2 := by rw [sum_add_distrib,←sum_div,h₂,hr,add_zero]


end
end JointSlope
