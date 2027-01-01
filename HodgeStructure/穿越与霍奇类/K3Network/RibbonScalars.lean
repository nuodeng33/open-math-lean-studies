import RibbonPair

namespace KSRibbon
variable {K : Type} [CommRing K] {u t : K}

def lam (z : K) := z*(1-z)
def low (t z : K) := 1+(t-1)*z
def high (t z : K) := (t-1)*lam z
def dual (u t z : K) := low u z*(1-delta u t*lam z)
def tip (u t z : K) := (t-1)^3*u^2*lam z

theorem product_low (ht : u*t=1) (z : K) :
    low u z * low t z = 1+delta u t*lam z := by
  calc
    _ = 1+delta u t*lam z + (u*t-1)*((2-t)*z+(t-1)*z^2) := by
      unfold low lam delta
      ring
    _ = _ := by rw [ht]; ring

theorem diagonal_top (ht : u*t=1) (z : K) :
    dual u t z * low t z = 1-d₀ u t (lam z) := by
  unfold dual
  rw [mul_right_comm,product_low ht]
  simp only [d₀,smul_eq_mul]
  ring

theorem diagonal_bottom (u t z : K) :
    tip u t z * high t z = d₀ u t (lam z) := by
  simp only [tip,high,d₀,delta,smul_eq_mul]
  ring

theorem off_right (u t z : K) :
    dual u t z * high t z = d₁ u t (lam z) (z*lam z) := by
  simp only [dual,low,high,d₁,smul_eq_mul]
  ring

theorem off_left (u t z : K) :
    tip u t z * low t z = d₂ u t (lam z) (z*lam z) := by
  simp only [tip,low,d₂,smul_eq_mul]
  ring

theorem frame_sum (ht : u*t=1) (z : K) :
    low t z * dual u t z + high t z * tip u t z = 1 := by
  rw [mul_comm (low t z),mul_comm (high t z),diagonal_top ht,diagonal_bottom]
  abel

theorem lam_flip (z : K) : lam (1-z) = lam z := by unfold lam; ring

theorem small_side (ht : u*t=1) (z : K) :
   z ∣ u*low t (1-z)-low t z ∧ z ∣ u*high t (1-z)-high t z ∧
   z ∣ t*dual u t (1-z)-dual u t z ∧ z ∣ t*tip u t (1-z)-tip u t z := by
  have ht' : t*u=1 := by rw [mul_comm,ht]
  refine ⟨⟨-((u+1)*(t-1)),?_⟩,⟨(u-1)*(t-1)*(1-z),?_⟩,
    ⟨-((t+1)*(u-1)*(1-delta u t*lam z)),?_⟩,⟨(t-1)^4*u^2*(1-z),?_⟩⟩
  · calc
      _ = z * -((u+1)*(t-1)) + (u*t-1) := by unfold low; ring
      _ = _ := by rw [ht]; ring
  · rw [high,high,lam_flip,lam]; ring
  · rw [dual,dual,lam_flip]
    generalize 1-delta u t*lam z = c
    calc
      _ = z * -((t+1)*(u-1)*c) + (t*u-1)*c := by unfold low; ring
      _ = _ := by rw [ht']; ring
  · rw [tip,tip,lam_flip,lam]; ring

theorem other_side {a b x s : K} (h : s ∣ a*x-b) (w : a*t=1) :
    s ∣ t*b-x := by
  obtain ⟨c,hc⟩ := h
  refine ⟨-t*c,?_⟩
  calc
    _ = -t*(a*x-b) + (a*t-1)*x := by ring
    _ = _ := by rw [hc,w]; ring

theorem large_side (ht : u*t=1) (z : K) :
   (1-z) ∣ t*low t (1-z)-low t z ∧ (1-z) ∣ t*high t (1-z)-high t z ∧
   (1-z) ∣ u*dual u t (1-z)-dual u t z ∧ (1-z) ∣ u*tip u t (1-z)-tip u t z := by
  have ht' : t*u=1 := by rw [mul_comm,ht]
  obtain ⟨a,b,c,d⟩ := small_side ht (1-z)
  rw [sub_sub_cancel] at a b c d
  exact ⟨other_side a ht,other_side b ht,other_side c ht',other_side d ht'⟩

end KSRibbon