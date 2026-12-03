import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace MF25.DoubleContactThreshold
open Set

/-- Once the real maximum is attained, its value is the unique threshold
where all corrected quotient values are nonnegative and one is zero. -/
theorem positive_threshold {ι : Type*} (g q : ι → ℝ) (m : ℝ) (b : ι)
    (hp : ∀ x, 0 < g x) (hb : -q b/g b=m) (hm : ∀ x, -q x/g x≤m)
    (u : ℝ) :
    ((∀ x, 0 ≤ q x + u*g x) ↔ m≤u) ∧
    (((∀ x, 0 ≤ q x+u*g x) ∧ ∃ x, q x+u*g x=0) ↔ u=m) := by
  have point (x : ι) (v : ℝ) : 0 ≤ q x+v*g x ↔ -q x/g x≤v := by
    rw [div_le_iff₀ (hp x)]
    constructor <;> intro h <;> linarith
  have eqv : (∀ x, 0 ≤ q x+u*g x) ↔ m≤u := by
    constructor
    · intro h
      rw [← hb]
      exact (point b u).mp (h b)
    · intro hu x
      exact (point x u).mpr ((hm x).trans hu)
  refine ⟨eqv, ?_⟩
  constructor
  · rintro ⟨hall,x,hx⟩
    have h_eq : -q x/g x=u := (div_eq_iff (hp x).ne').mpr (by linarith)
    exact le_antisymm (h_eq ▸ hm x) (eqv.mp hall)
  · rintro rfl
    refine ⟨eqv.mpr le_rfl,b,?_⟩
    have h := (div_eq_iff (hp b).ne').mp hb
    linarith

/-- The bounded-plus-unbounded node chart has exactly these two leading
coordinates, without choosing a sign or adjoining a radical. -/
theorem far_node {K : Type*} [Field K] [CharZero K] (u s h : K)
    (hq : 4*s*(1+u)=h) (hd : 28+6*u=0) :
    u= -14/3 ∧ s= -3*h/44 := by
  have hu : u= -14/3 := by linear_combination (1/6:K)*hd
  rw [hu] at hq
  exact ⟨hu,by linear_combination (-3/44:K)*hq⟩

theorem outer_cubic {K : Type*} [Field K] [CharZero K] (d y : K)
    (h : 308*d^3+7*y/40=0) : d^3= -y/1760 := by
  linear_combination (1/308:K)*h

theorem full_contact_length : 7*5+22*1+22*3+22*30=(783:ℕ) := by decide
end MF25.DoubleContactThreshold

#print axioms MF25.DoubleContactThreshold.positive_threshold
#print axioms MF25.DoubleContactThreshold.far_node
#print axioms MF25.DoubleContactThreshold.outer_cubic
#print axioms MF25.DoubleContactThreshold.full_contact_length
