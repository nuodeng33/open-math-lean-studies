import SlotPlanWitness

namespace SlotPlan

def Sign (x : ℤ) := x = 1 ∨ x = -1

def Slice (r : Row) (s z : ℤ) : Prop :=
  ∃ b x y : ℤ, Sign b ∧ 0 ≤ x ∧ x ≤ r.u ∧ 0 ≤ y ∧ y ≤ r.v ∧
    z = s * (r.u+r.v-x-y) + b * (r.c+x-y)

theorem positive_max (r : Row) :
    Slice r 1 (r.u+r.v+front r) ∧ ∀ z, Slice r 1 z → z ≤ r.u+r.v+front r := by
  have hu := r.hu
  have hv := r.hv
  unfold front mag
  constructor
  · refine ⟨if 0 ≤ r.c then 1 else -1,0,0,?_,Int.le_refl _,hu,Int.le_refl _,hv,?_⟩
    · unfold Sign; split <;> omega
    · split <;> simp only [Int.one_mul,Int.neg_mul] <;> omega
  · rintro z ⟨b,x,y,h,hx,ux,hy,vy,k⟩
    rcases h with rfl | rfl <;> simp only [Int.one_mul,Int.neg_mul] at k <;> omega

theorem negative_max (r : Row) :
    Slice r (-1) (r.u+r.v+back r) ∧ ∀ z, Slice r (-1) z → z ≤ r.u+r.v+back r := by
  have hu := r.hu
  have hv := r.hv
  unfold back mag
  constructor
  · refine ⟨if 0 ≤ r.c+r.u-r.v then 1 else -1,r.u,r.v,?_,hu,Int.le_refl _,hv,Int.le_refl _,?_⟩
    · unfold Sign; split <;> omega
    · split <;> simp only [Int.one_mul,Int.neg_mul] <;> omega
  · rintro z ⟨b,x,y,h,hx,ux,hy,vy,k⟩
    rcases h with rfl | rfl <;> simp only [Int.one_mul,Int.neg_mul] at k <;> omega

end SlotPlan
