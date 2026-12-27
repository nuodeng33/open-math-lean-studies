import FirstPoleRescale

/-! The first three comparisons in the low-displacement argument.
The constant term is allowed to have an arbitrary pole initially. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
noncomputable section
set_option maxHeartbeats 980000
set_option maxRecDepth 14000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ)

def size (s r : K) := max (v s) (v r)

def errorBound (s r c : K) := max (size v s r) (v c)

/-- These are the degree eleven, ten and nine estimates, before
comparing the constant and the two nonconstant displacements. -/
structure Initial (s r c k l : K) : Prop where
  k_le : v k ≤ 1
  l_le : v l ≤ 1
  eleven : v (s*r) ≤ errorBound v s r c
  ten : v (2*c*s+r^2-k*s^2) ≤ errorBound v s r c
  nine : v (2*c*r-l*s^2) ≤ errorBound v s r c

variable {s r c k l : K} (two : v 2=1) (h : Initial v s r c k l)
    (pole : 1 < size v s r)

include two h pole in
theorem constant_bound : v c ≤ size v s r := by
  let Q := size v s r
  have hq : 0 < Q := zero_lt_one.trans pole
  have hs : v s ≤ Q := le_max_left _ _
  have hr : v r ≤ Q := le_max_right _ _
  by_contra! hc
  have comp : errorBound v s r c < v c*Q := by
    rw [errorBound,max_eq_right hc.le]
    have ht := mul_lt_mul_of_pos_left pole (hq.trans hc)
    rwa [mul_one] at ht
  have square {a b : K} (ha : v a ≤ 1) (hb : v b ≤ Q) :
      v (a*b^2) < v c*Q := by
    rw [map_mul,map_pow,pow_two]
    exact (mul_le_of_le_one_left zero_le ha).trans_lt
      ((mul_le_mul hb hb zero_le zero_le).trans_lt (mul_lt_mul_of_pos_right hc hq))
  have r2 : v (r^2) < v c * Q := by
    simpa only [one_mul] using square (a:=1) (by rw [map_one]) hr
  have u : v (2*c*s) < v c*Q := by
    have f := v.map_sub_lt (v.map_add_lt (h.ten.trans_lt comp) (square h.k_le hs)) r2
    rwa [sub_add_cancel,add_sub_cancel_right] at f
  have w : v (2*c*r) < v c*Q := by
    have f := v.map_add_lt (h.nine.trans_lt comp) (square h.l_le hs)
    rwa [sub_add_cancel] at f
  rw [map_mul,map_mul,two,one_mul] at u w
  rcases le_total (v s) (v r) with e|e
  · have he : Q=v r := max_eq_right e
    exact (not_lt_of_ge (show v c*Q ≤ v c*v r by rw [he])) w
  · have he : Q=v s := max_eq_left e
    exact (not_lt_of_ge (show v c*Q ≤ v c*v s by rw [he])) u

include two h pole in
theorem lower_pivots :
    1 < v s ∧ v r ≤ 1 ∧ v c ≤ v s ∧ v (2*c-k*s) ≤ 1 ∧ v (s*l) ≤ 1 := by
  have hc := constant_bound v two h pole
  have same : errorBound v s r c = size v s r := max_eq_left hc
  have h11 := h.eleven
  have h10 := h.ten
  have h9 := h.nine
  rw [same] at h11 h10 h9
  rw [map_mul] at h11
  have qpos := zero_lt_one.trans pole
  have hr : v r ≤ 1 := by
    rcases le_total (v s) (v r) with le|le
    · have eq : size v s r = v r := max_eq_right le
      have hr0 : 0 < v r := qpos.trans_eq eq
      have hs : v s ≤ 1 := by
        apply (mul_le_mul_iff_left₀ hr0).mp
        rw [one_mul]
        exact h11.trans_eq eq
      have p : v (2*c*s) ≤ size v s r := by
        rw [map_mul,map_mul,two,one_mul]
        exact (mul_le_of_le_one_right zero_le hs).trans hc
      have q : v (k*s^2) ≤ size v s r :=
        (Six.times_bounded v h.k_le (by rw [map_pow];exact pow_le_one₀ zero_le hs)).trans pole.le
      have u := v.map_sub_le (v.map_add_le h10 q) p
      rw [sub_add_cancel,add_sub_cancel_left,map_pow,pow_two,eq] at u
      apply (mul_le_mul_iff_left₀ hr0).mp
      rwa [one_mul]
    · have eq : size v s r = v s := max_eq_left le
      apply (mul_le_mul_iff_right₀ (qpos.trans_eq eq)).mp
      rw [mul_one]
      exact h11.trans_eq eq
  have hs : 1 < v s := by
    by_contra! hs
    exact (not_lt_of_ge (max_le hs hr)) pole
  have eq : size v s r=v s := max_eq_left (hr.trans hs.le)
  rw [eq] at h10 h9 hc
  have r2 : v (r^2)≤v s := by
    rw [map_pow]
    exact (pow_le_one₀ zero_le hr).trans hs.le
  have cr : v (2*c*r) ≤ v s := by
    rw [map_mul,map_mul,two,one_mul]
    exact (mul_le_of_le_one_right zero_le hr).trans hc
  have cut : ∀ x : K, v (x*s) ≤ v s → v x ≤ 1 := by
    intro x hx
    rw [map_mul] at hx
    apply (mul_le_mul_iff_left₀ (zero_lt_one.trans hs)).mp
    rwa [one_mul]
  refine ⟨hs,hr,hc,cut _ ?_,cut _ ?_⟩
  · rw [show (2*c-k*s)*s=2*c*s+r^2-k*s^2-r^2 by ring]
    exact v.map_sub_le h10 r2
  · rw [show s*l*s=2*c*r-(2*c*r-l*s^2) by ring]
    exact v.map_sub_le cr h9

#print axioms constant_bound
#print axioms lower_pivots
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
