namespace PrymEuler

def cost (d : Nat) := d + 3 - (d - 1) / 2 + 2

theorem six (d : Nat) (hd : 0 < d) : 6 ≤ cost d := by
  unfold cost
  omega

theorem exactOrder (d : Nat) (hd : 0 < d) (hc : cost d ≤ 6) : d = 1 := by
  unfold cost at hc
  omega

theorem lower (d e f z δ : Nat) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hz : z+4 = cost d + cost e + cost f + 10 + 2 + δ) :
    26 ≤ z := by
  have := six d hd
  have := six e he
  have := six f hf
  omega

theorem forcedOrders (d e f z δ : Nat) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hz : z+4 = cost d + cost e + cost f + 10 + 2 + δ) (hu : z ≤ 26) :
    d = 1 ∧ e = 1 ∧ f = 1 ∧ δ = 0 := by
  have := six d hd
  have := six e he
  have := six f hf
  exact ⟨exactOrder _ hd (by omega), exactOrder _ he (by omega),
    exactOrder _ hf (by omega), by omega⟩

end PrymEuler