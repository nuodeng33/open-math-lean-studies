import SecondPoleLinkPeakExtraWeight
import Mathlib.Tactic.LinearCombination

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Ten
noncomputable section
set_option maxHeartbeats 1750000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {t c s r p g a : K}


/-- Only the displayed coefficients enter the comparison. J is read
at zero displacement, while p refers to the actual eleventh prefix. -/
structure Pair (v : Valuation K Γ) (t c s r p g a : K) : Prop where
  two : v 2=1
  param : v p≤1
  fifth : v g≤1
  odd : v a≤1
  eleven : ∃ O J W, v O≤1 ∧ v J≤1 ∧ v W≤1 ∧
    0=O-t*J+s*p*W-c*p+2*s*r
  nine : ∃ O L D H P S, v O≤1 ∧ v L≤1 ∧ v D≤1 ∧ v H≤v p ∧ v P≤1 ∧ v S≤1 ∧
    2*c*r-t^2*g=c*H-O-t*L+s*D+s^2*a+r*(P-2*S*s)

theorem right {x y : K} {u : Γ} (hx : v x≤u) (hy : v y≤1) : v (x*y)≤u := by
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le hy).trans hx

theorem left {x y : K} {u : Γ} (hx : v x≤1) (hy : v y≤u) : v (x*y)≤u := by
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le hx).trans hy

theorem pair {x y : K} {u z : Γ} (hx : v x≤u) (hy : v y≤z) : v (x*y)≤u*z := by
  rw [map_mul]
  exact mul_le_mul hx hy zero_le zero_le

variable (h : Pair v t c s r p g a)
include h

theorem Pair.balance {T : Γ} (one : 1≤T) (ht : v t≤T) (hs : v s≤T) :
    v (c*p-2*s*r)≤T := by
  obtain ⟨O,J,W,b,d,e,eq⟩ := h.eleven
  rw [show c*p-2*s*r=O-t*J+s*p*W by linear_combination eq]
  exact v.map_add_le (v.map_sub_le (b.trans one) (right ht d)) (right (right hs h.param) e)

theorem Pair.shift {T : Γ} (one : 1≤T) (ht : v t≤T) (hs : v s≤T) (hc : v c≤T) :
    v s*v r≤T := by
  have b := v.map_sub_le (right hc h.param) (h.balance one ht hs)
  rwa [sub_sub_cancel,map_mul,map_mul,h.two,one_mul] at b

theorem Pair.constant {T : Γ} (one : 1≤T) (ht : v t≤T) (hs : v s≤T) (hr : T<v r) :
    v c≤T ∧ v s<1 := by
  have tp := zero_lt_one.trans_le one
  have rp := tp.trans hr
  have bound : v c≤T := by
    by_contra! big
    obtain ⟨O,L,D,H,P,S,b,d,e,k,j,l,eq⟩ := h.nine
    have cp := tp.trans big
    have tu : T<v c*v r := big.trans (lt_mul_of_one_lt_right cp (one.trans_lt hr))
    have sq : T*T<v c*v r :=
      (mul_lt_mul_of_pos_right big tp).trans (mul_lt_mul_of_pos_left hr cp)
    have q : v (2*c*r)<v c*v r := by
      rw [show 2*c*r=c*H-O-t*L+s*D+s^2*a+r*(P-2*S*s)+t^2*g by linear_combination eq]
      apply v.map_add_lt
      · apply v.map_add_lt
        · apply v.map_add_lt
          · apply v.map_add_lt
            · apply v.map_sub_lt
              · exact v.map_sub_lt ((right le_rfl (k.trans h.param)).trans_lt
                  (lt_mul_of_one_lt_right cp (one.trans_lt hr))) ((b.trans one).trans_lt tu)
              exact (right ht d).trans_lt tu
            exact (right hs e).trans_lt tu
          rw [pow_two]
          exact (right (pair hs hs) h.odd).trans_lt sq
        rw [map_mul,mul_comm]
        apply mul_lt_mul_of_pos_right _ rp
        exact v.map_sub_lt ((j.trans one).trans_lt big)
          ((left (right h.two.le l) hs).trans_lt big)
      rw [pow_two]
      exact (right (pair ht ht) h.fifth).trans_lt sq
    rw [map_mul,map_mul,h.two,one_mul] at q
    exact lt_irrefl _ q
  refine ⟨bound,?_⟩
  apply (mul_lt_mul_iff_left₀ rp).mp
  rw [one_mul]
  exact (h.shift one ht hs bound).trans_lt hr

theorem Pair.pole (ht : v t≤1) (hs : v s≤1) (hr : v r≤1) (hc : 1<v c) :
    v p<1 ∧ v r<1 := by
  obtain ⟨O,L,D,H,P,S,b,d,e,k,j,l,eq⟩ := h.nine
  have cp := zero_lt_one.trans hc
  have pc : v (c*p)≤1 := by
    have m := v.map_add_le (h.balance le_rfl ht hs) (right (right h.two.le hs) hr)
    rwa [sub_add_cancel] at m
  have ch : v (c*H)≤1 := by
    rw [map_mul] at pc ⊢
    exact (mul_le_mul_of_nonneg_left k zero_le).trans pc
  have rc : v (2*c*r)≤1 := by
    rw [show 2*c*r=c*H-O-t*L+s*D+s^2*a+r*(P-2*S*s)+t^2*g by linear_combination eq,
      pow_two,pow_two]
    exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_sub_le (v.map_sub_le ch b) (right ht d)) (right hs e))
      (right (right hs hs) h.odd))
      (right hr (v.map_sub_le j (right (right h.two.le l) hs))))
      (right (right ht ht) h.fifth)
  rw [map_mul] at pc
  rw [map_mul,map_mul,h.two,one_mul] at rc
  have strict {x : Γ} (u : v c*x≤1) : x<1 := by
    apply (mul_lt_mul_iff_right₀ cp).mp
    rw [mul_one]
    exact u.trans_lt hc
  exact ⟨strict pc,strict rc⟩

theorem Pair.large (big : 1<v s) (ht : v t≤v s) (sq : v t^2≤v s) (hc : v c≤v s) :
    v r≤1 ∧ v a<1 := by
  obtain ⟨O,L,D,H,P,S,b,d,e,k,j,l,eq⟩ := h.nine
  have pos := zero_lt_one.trans big
  have hr : v r≤1 := by
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [mul_one]
    exact h.shift big.le ht le_rfl hc
  have q : v (s^2*a)≤v s := by
    rw [show s^2*a=2*c*r-t^2*g-(c*H-O-t*L+s*D)-r*(P-2*S*s) by linear_combination -eq]
    exact v.map_sub_le (v.map_sub_le (v.map_sub_le (right (left h.two.le hc) hr)
      (right (by rwa [map_pow]) h.fifth)) (v.map_add_le
        (v.map_sub_le (v.map_sub_le (right hc (k.trans h.param)) (b.trans big.le)) (right ht d))
        (right le_rfl e))) (left hr (v.map_sub_le (j.trans big.le) (left (right h.two.le l) le_rfl)))
  rw [map_mul,map_pow] at q
  refine ⟨hr,?_⟩
  apply (mul_lt_mul_iff_right₀ (pow_pos pos 2)).mp
  rw [mul_one,pow_two]
  rw [pow_two] at q
  exact q.trans_lt (lt_mul_of_one_lt_right pos big)

#print axioms Pair
#print axioms right
#print axioms left
#print axioms pair
#print axioms Pair.balance
#print axioms Pair.shift
#print axioms Pair.constant
#print axioms Pair.pole
#print axioms Pair.large
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Ten
