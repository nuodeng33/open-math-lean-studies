import MAISO4Budget
/-! # The exact two-dimensional angular bound, with no sign restrictions -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}


theorem angle (ha : 0 < a) (hb : 0 < b^2+c^2)
    (ht : 0 ≤ t) (hz : t + x^2 + y^2 = 1) (hn : (b*x+c*y)^2 = a^2*t) :
    let r := (b^2+c^2)/(a^2+(b^2+c^2))
    let w := b^2/(b^2+c^2)
    let z := x^2/(1-t)
    t ≤ r ∧ r < 1 ∧ 0 ≤ w ∧ w ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 ∧
      r*(1-r)*(w-z)^2 ≤ r-t := by
  let L := b^2+c^2
  let N := a^2+L
  let r := L/N
  have hl : 0 < L := hb
  have hn' : 0 < N := by unfold N; positivity
  have hdet : (b*y-c*x)^2 = L-N*t := by
    unfold N L
    linear_combination (b^2+c^2)*hz - hn
  have hr : t ≤ r := (le_div_iff₀ hn').mpr (by nlinarith [sq_nonneg (b*y-c*x)])
  have hur : r < 1 := (div_lt_one hn').mpr (by unfold N; nlinarith)
  have hu : 0 < 1-t := sub_pos.mpr (hr.trans_lt hur)
  refine ⟨hr,hur,div_nonneg (sq_nonneg _) hl.le,(div_le_one hl).mpr (by nlinarith),
    div_nonneg (sq_nonneg _) hu.le,(div_le_one hu).mpr (by nlinarith),?_⟩
  have hp : (b*y+c*x)^2 ≤ L*(1-t) := by
    unfold L
    nlinarith only [sq_nonneg (b*x-c*y),congrArg (fun k => (b^2+c^2)*k) hz]
  have hq : (b^2/L - x^2/(1-t))^2 ≤ (L-N*t)/(L*(1-t)) := by
    have he : b^2/L-x^2/(1-t) = (b*y-c*x)*(b*y+c*x)/(L*(1-t)) := by
      field_simp
      linear_combination -b^2*hz
    rw [he,div_pow,mul_pow,hdet]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpos : 0 ≤ L-N*t := hdet ▸ sq_nonneg (b*y-c*x)
    have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ (L-N*t)*(L*(1-t)) by positivity)
    linarith only [hm]
  change r*(1-r)*(b^2/L-x^2/(1-t))^2 ≤ r-t
  have hr0 := ht.trans hr
  calc
    _ ≤ r*(1-t)*((L-N*t)/(L*(1-t))) := by gcongr
    _ = _ := by unfold r; field_simp

#print axioms angle

end
end MAIS.O4.Dense
