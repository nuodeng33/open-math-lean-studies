import SlotPlanPeak

namespace SlotPlan

theorem complete {rs ss : List Row} {t : ℤ} (h : Pairing rs ss t)
    (free : ∀ r ∈ ss, r.u = 0 ∨ r.v = 0) (a : ℤ) :
    ∃ n, Seen rs a n ∧ (∀ k, Seen rs a k → k ≤ n) ∧
      Cost ss (a+t) (n-t) ∧ ∀ k, Cost ss (a+t) k → n ≤ t+k := by
  exact ⟨level rs a,(peak rs a).1,(peak rs a).2,saturated h free a⟩

theorem exact_test {rs ss : List Row} {t a n : ℤ} (h : Pairing rs ss t)
    (p : Seen rs a n) (l : ∀ j, Seen rs a j → j ≤ n) :
    Cost ss (a+t) (n-t) ↔ width rs + tot lo ss - t ≤ n := by
  have a₁ := (peak rs a).2 n p
  have a₂ := l _ (peak rs a).1
  rw [Int.le_antisymm a₁ a₂, support_iff h]
  unfold level
  omega

def twin (m : ℕ) : Row := ⟨m,m,0,by omega,by omega⟩

theorem missing (m : ℕ) :
    level [twin m] (-m) = m ∧
    Cost [twin m] (-m) (2*(m:ℤ)+(m:ℤ)%2) ∧
    ∀ n, Cost [twin m] (-m) n → 2*(m:ℤ)+(m:ℤ)%2 ≤ n := by
  have e : level [twin m] (-m) = m := by
    simp only [level,endpoint,tot,width,front,back,twin,mag]
    omega
  have b : width [twin m] + value [twin m] (-m) = 2*(m:ℤ)+(m:ℤ)%2 := by
    simp only [width,value,floorBound,tot,front,back,lo,twin,mag]
    omega
  refine ⟨e,?_,?_⟩
  · unfold Cost
    rw [← b, show width [twin m] + value [twin m] (-m) - width [twin m] =
        value [twin m] (-m) by omega]
    exact realized _ _
  · intro n u
    unfold Cost at u
    have z := minimum u
    omega

theorem closed (m : ℕ) :
    Cost [twin 0] (-(m:ℤ)+m) (level [twin m] (-m) - m) ∧
    (¬ Cost [twin m] (-m) m ↔ 0 < m) := by
  have h : Pairing [twin m] [twin 0] (m:ℤ) := by
    simpa only [Int.add_zero] using Pairing.add (r:=twin m) (s:=twin 0)
      (t:=m) rfl (by simp [twin]) (by simp [twin]) (by omega) Pairing.nil
  have b := missing m
  refine ⟨(saturated h (by simp [twin]) (-(m:ℤ))).1,?_⟩
  constructor
  · intro k
    by_contra! z
    have l : (2:ℤ)*m+(m:ℤ)%2 = m := by omega
    have tm := b.2.1
    rw [l] at tm
    exact k tm
  · intro mpos w
    have e := b.2.2 _ w
    omega

end SlotPlan
