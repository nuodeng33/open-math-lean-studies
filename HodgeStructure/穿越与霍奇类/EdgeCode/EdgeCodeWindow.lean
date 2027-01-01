import EdgeCodeDegree

namespace EdgeCode

variable {V : Type*} [Fintype V] {E : V → V → Prop} {v : V}
    {d : ℕ}

theorem mixed_window (g : linked E v) (hd : Odd d) (hv : Odd (Fintype.card V))
    (a b u : ℕ) :
    mixed E v d a b u ↔ d ≤ a ∧ Fintype.card V ≤ b ∧
        3*(d+Fintype.card V) ≤ 2*u ∧ 2*u+3*(d+Fintype.card V) ≤ 6*(a+b) := by
  constructor
  · rintro ⟨s,c,h,ha,hb,hf⟩
    have := floor_slots g h
    have := endpoints hf
    omega
  · rintro ⟨ha,hb,h1,h2⟩
    refine ⟨d,_,ready E v hd,ha,minimum_size.le.trans hb,?_⟩
    rw [minimum_size]
    exact all_degrees (parity_ok hd hv) (by omega) h1 h2

theorem single_window (g : linked E v) (hd : Odd d) (hv : Odd (Fintype.card V))
    (m u : ℕ) :
    single E v d m u ↔ d+Fintype.card V ≤ m ∧
        3*(d+Fintype.card V) ≤ 2*u ∧ 2*u+3*(d+Fintype.card V) ≤ 6*m := by
  constructor
  · rintro ⟨s,c,h,hf⟩
    have := floor_slots g h
    have := endpoints hf
    omega
  · rintro ⟨hm,h1,h2⟩
    refine ⟨d,_,ready E v hd,?_⟩
    rw [minimum_size]
    exact all_degrees (parity_ok hd hv) hm h1 h2

end EdgeCode
