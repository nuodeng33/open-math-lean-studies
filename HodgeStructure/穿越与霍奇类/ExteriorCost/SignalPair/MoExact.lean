import MoTotals

namespace SignalPair

variable {m t r : ℤ}

def room (m r : ℤ) := ∃ t, window m t r ∧ r < 2*t

theorem basic (hm : 2 ≤ m) (hr : 1 ≤ r) :
    (∃ t, window m t r) ↔ m%2 = 0 ∨ 2 ≤ r := by
  constructor
  · rintro ⟨t,h⟩
    unfold window at h
    omega
  · intro e
    by_cases u : m%2=0
    · exact ⟨1,by unfold window; omega⟩
    · exact ⟨2,by unfold window; omega⟩

theorem first_two {r m : ℤ} (hm : 2 ≤ m) (hr : r = 1 ∨ r = 2) :
    room m r ↔ (m - r) % 2 = 1 := by
  constructor
  · rintro ⟨t,h,u⟩
    unfold window at h
    omega
  · intro a
    exact ⟨r,by unfold window; omega,by omega⟩

theorem many (hr : 3 ≤ r) :
    room m r ↔ r + 2 < 2*m := by
  constructor
  · rintro ⟨t,h,u⟩
    unfold window at h
    omega
  · intro a
    by_cases h : m-1 ≤ r
    · exact ⟨m-1,by unfold window; omega,by omega⟩
    · by_cases s : r%2 = (m-1)%2
      · exact ⟨r,by unfold window; omega,by omega⟩
      · exact ⟨r-1,by unfold window; omega,by omega⟩

theorem cursor {n h : ℤ} (hn : 1 ≤ n) (hr : 3 ≤ r) :
    room (h*n) r ↔ (r+2)/(2*n)+1 ≤ h := by
  rw [many hr,Int.add_one_le_iff,Int.ediv_lt_iff_lt_mul (show 0 < 2*n by omega)]
  ring_nf

def priced (I : Type) [Fintype I] (h r : ℤ) : Prop :=
  ∃ (A B : I → I → ℤ) (J : ℤ), Rows A B h J ∧ AllTypes A B r ∧ ¬Excess A B r

variable {I H : Type} [Fintype I] [Fintype H] [Nonempty I] [Nonempty H]

theorem coincide :
    priced I (Fintype.card H) r ↔ room ((Fintype.card H : ℤ)*Fintype.card I) r := by
  constructor
  · rintro ⟨A,B,J,g,w,d⟩
    rw [threshold g] at d
    obtain ⟨x,y,v,_,e⟩ := w _ (label_sgn fun _ => true)
    obtain ⟨i⟩ := ‹Nonempty I›
    have a := (fixed_signs g e (label_sgn _) i).2.2
    exact ⟨_,necessary g w,by omega⟩
  · rintro ⟨t,w,l⟩
    obtain ⟨A,B,J,g,u,H⟩ := all_counts.mpr w
    exact ⟨A,B,J,g,H,by rw [threshold g,u]; omega⟩

theorem limit (hr : 3 ≤ r) :
    priced I (Fintype.card H) r ↔
      (r+2)/(2 * Fintype.card I : ℤ)+1 ≤ Fintype.card H := by
  have p := Fintype.card_pos (α := I)
  rw [coincide,cursor (by omega) hr]

end SignalPair
