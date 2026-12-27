import SecondPoleLinkPeakExtraTenRows

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Ten
noncomputable section
set_option maxHeartbeats 1750000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {t c s r p g a : K}


theorem Pair.odd_products (h : Pair v t c s r p g a) {T : Γ}
    (one : 1≤T) (ht : v t≤T) (hs : v s≤T) (hr : v r≤T) :
    v (c*p)≤T^2 ∧ v (c*r)≤T^2 := by
  have m : T≤T*T := le_mul_of_one_le_right zero_le one
  have pc : v (c*p)≤T*T := by
    have e := v.map_add_le ((h.balance one ht hs).trans m)
      (pair (left h.two.le hs) hr)
    rwa [sub_add_cancel] at e
  obtain ⟨O,L,D,H,P,S,b,d,e,k,j,l,eq⟩ := h.nine
  have ch : v (c*H)≤T*T := by
    rw [map_mul] at pc ⊢
    exact (mul_le_mul_of_nonneg_left k zero_le).trans pc
  have rc : v (2*c*r)≤T*T := by
    rw [show 2*c*r=c*H-O-t*L+s*D+s^2*a+r*(P-2*S*s)+t^2*g by linear_combination eq,
      pow_two,pow_two]
    exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_sub_le (v.map_sub_le ch ((b.trans one).trans m)) ((right ht d).trans m))
        ((right hs e).trans m)) (right (pair hs hs) h.odd))
      (pair hr (v.map_sub_le (j.trans one) (left (right h.two.le l) hs))))
      (right (pair ht ht) h.fifth)
  rw [mul_assoc,map_mul,h.two,one_mul] at rc
  rw [pow_two]
  exact ⟨pc,rc⟩

theorem Pair.even_pole (h : Pair v t c s r p g a)
    (ht : v t≤1) (hs : v s≤1) (hc : 1<v c) :
    v p<1 ∧ v r<1 := by
  apply h.pole ht hs _ hc
  by_contra! r
  exact hc.not_ge (h.constant le_rfl ht hs r).1

theorem Pair.linear_bound (h : Pair v t c s r p g a) (k : Row v t c s r g r)
    (three : v 3=1) (big : 1<v t) (small : v s≤v t) :
    v r≤v t := by
  by_contra! lt
  obtain ⟨c,s⟩ := h.constant big.le le_rfl small lt
  exact k.linear three big s c h.fifth lt

#print axioms Pair.odd_products
#print axioms Pair.even_pole
#print axioms Pair.linear_bound
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Ten
