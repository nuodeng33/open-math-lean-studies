module
public import RollingFourier.Schedule
@[expose] public section

/-! Chapter 5, original candidate window. The selected elements and the
deficiency test are both computed on the window with denominator 100. -/
namespace MultiplicationBudget.RollingFourier.Printed100
open Finset
noncomputable section

def qualifies (c : ℕ → ℝ) (K θ : ℝ) (W : Finset ℕ) :=
  W.filter (fun i => 2 - θ < c i / K ∧ c i / K < 2 - θ/2)

def shortfall (c : ℕ → ℝ) (K θ : ℝ) (W : Finset ℕ) : Prop :=
  ((qualifies c K θ W).card : ℝ) < θ * W.card / 8

def useWindow (c : ℕ → ℝ) (K θ : ℝ) (W : Finset ℕ) : Finset ℕ := by
  classical
  exact if shortfall c K θ W then W else qualifies c K θ W

theorem useWindow_card (c : ℕ → ℝ) (K θ : ℝ) (W : Finset ℕ) :
    (useWindow c K θ W).card = candidateCount W.card (qualifies c K θ W).card θ := by
  classical
  unfold useWindow candidateCount shortfall
  split <;> rfl

theorem size_lower (L K θ : ℝ) (j : ℕ) (hθ : 0 < θ)
    (hfloor : 2 ≤ L*K/(100*(j:ℝ)^2)) {x : ℝ}
    (hx : θ*(windowSize L K j : ℝ)/8 ≤ x) :
    (1/1600 : ℝ)*θ*L*K/(j:ℝ)^2 ≤ x := by
  have half : L*K/(100*(j:ℝ)^2)/2 ≤ (windowSize L K j:ℝ) := by
    unfold windowSize
    linarith only [hfloor,Nat.lt_floor_add_one (L*K/(100*(j:ℝ)^2))]
  refine le_trans ?_ hx
  rw [show (1/1600 : ℝ)*θ*L*K/(j:ℝ)^2 = θ*(L*K/(100*(j:ℝ)^2)/2)/8 by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left half hθ.le) (by norm_num)

theorem useWindow_facts (c : ℕ → ℝ) (L K θ : ℝ) (W : Finset ℕ)
    (j : ℕ) (hw : W.card = windowSize L K j)
    (hθ : 0 < θ) (hθ8 : θ ≤ 8) (hk : 0 < K)
    (hfloor : 2 ≤ L*K/(100*(j:ℝ)^2)) :
    useWindow c K θ W ⊆ W ∧
    (1/1600 : ℝ)*θ*L*K/(j:ℝ)^2 ≤ ((useWindow c K θ W).card : ℝ) ∧
    (shortfall c K θ W ∨
      ∀ i ∈ useWindow c K θ W, 2*K - c i ≤ θ*K) := by
  classical
  refine ⟨?_,?_,?_⟩
  · unfold useWindow
    split
    · exact Subset.rfl
    exact filter_subset _ _
  · apply size_lower L K θ j hθ hfloor
    rw [useWindow_card,hw]
    exact candidate_lower _ _ θ hθ8
  by_cases h : shortfall c K θ W
  · exact Or.inl h
  right
  rw [useWindow,ite_eq_right h]
  intro i hi
  have lo := (lt_div_iff₀ hk).mp (mem_filter.mp hi).2.1
  linarith only [lo]

#print axioms useWindow_card
#print axioms size_lower
#print axioms useWindow_facts
end
end MultiplicationBudget.RollingFourier.Printed100
