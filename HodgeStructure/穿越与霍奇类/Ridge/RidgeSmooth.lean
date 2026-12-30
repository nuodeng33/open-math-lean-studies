import RidgeOrder

namespace Ridge
variable {V : Type*} {Q : Quad V} {x w z : V} {p : ℤ}

def smoothZero (Q : Quad V) (p : ℤ) : Prop :=
  ∃ x w : V, p ∣ Q.q x ∧ ¬ p ∣ Q.b w x

def primitive (Q : Quad V) (p : ℤ) : Prop :=
  ∃ z : V, ¬ p ∣ Q.l z

theorem transfer_unit {a b : ℤ} (ha : ¬ p ∣ a) (hb : p ∣ b) : ¬ p ∣ a+b :=
  fun h => ha (by simpa only [add_sub_cancel_right] using dvd_sub h hb)

theorem swap_zero (hp : Prime p) (hq : p ∣ Q.q x) (hl : p ∣ Q.l x)
    (hw : ¬ p ∣ Q.b w x) (hu : ¬ p ∣ Q.l w) : seed Q p := by
  refine ⟨step Q w x,x,?_,?_,?_⟩
  · rw [doubled]
    exact dvd_mul_of_dvd_right hq _
  · rw [step,Q.polar,Q.diag]
    exact transfer_unit (fun e => (hp.dvd_or_dvd e).elim hw hw)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hq _) _)
  · rw [step,Q.linear]
    exact transfer_unit (fun e => (hp.dvd_or_dvd e).elim hw hu)
      (dvd_mul_of_dvd_right hl _)

theorem choose_zero (hp : Prime p) (hq : smoothZero Q p) (hl : primitive Q p) :
    seed Q p := by
  obtain ⟨x,w,hx,hw⟩ := hq
  obtain ⟨z,hz⟩ := hl
  by_cases nx : p ∣ Q.l x
  · by_cases nw : p ∣ Q.l w
    · by_cases nz : p ∣ Q.b z x
      · apply swap_zero (w := Q.add w z 1 1) hp hx nx
        · rw [Q.polar,one_mul,one_mul]
          exact transfer_unit hw nz
        · rw [Q.linear,one_mul,one_mul,add_comm]
          exact transfer_unit hz nw
      · exact swap_zero hp hx nx nz hz
    · exact swap_zero hp hx nx hw nw
  · exact ⟨x,w,hx,by rwa [Q.symm],nx⟩

theorem smooth_lower {n m r D : ℕ} (C : Data Q n (m^n) r D)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ m → smoothZero Q p)
    (full : ∀ p : ℕ, p.Prime → p ∣ m → primitive Q p) : m^n ∣ r := by
  apply denominator C
  intro q hq hd
  have h := hq.dvd_of_dvd_pow hd
  exact choose_zero (Nat.prime_iff_prime_int.mp hq) (smooth q hq h) (full q hq h)

end Ridge
