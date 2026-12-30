import RectCapBound

namespace RectCap

def tally (a b t r q : ℕ) :=
  ∃ p n : ℕ, p+n=r+2*q ∧
    (a+t)*(p-q) ≤ t*p ∧ (b+t)*(n-q) ≤ t*n

theorem single {a t p q : ℕ} (ha : 0<a) (w : (a+t)*(p-q) ≤ t*p) :
    p-q ≤ t*q/a := by
  apply (Nat.le_div_iff_mul_le ha).mpr
  rw [Nat.mul_comm]
  apply (boxes _ _ _ _).mp
  exact w.trans (Nat.mul_le_mul_left _ (by omega))

theorem exactTest (a b t r q : ℕ) (ha : 0<a) (hb : 0<b) :
    tally a b t r q ↔ balance a b t r q := by
  constructor
  · rintro ⟨p,n,s,hp,hn⟩
    exact Nat.le_trans (show r ≤ p-q+(n-q) by omega)
      (Nat.add_le_add (single ha hp) (single hb hn))
  · intro h
    obtain ⟨x,y,_,u,v,e⟩ := pack ha hb h
    refine ⟨x+q,y+q,e,?_,?_⟩
    · simpa using u
    · simpa using v

theorem six (r q : ℕ) : tally 1 1 2 r q ↔ r≤4*q := by
  rw [exactTest _ _ _ _ _ (by decide) (by decide)]
  unfold balance
  simp only [Nat.div_one]
  omega

theorem lowest_six (r k : ℕ) :
    (∃ q, tally 1 1 2 r q ∧ r+2*q ≤ k) ↔ r+2*((r+3)/4) ≤ k := by
  simp only [six]
  constructor
  · rintro ⟨q,x,y⟩
    omega
  · intro h
    exact ⟨(r+3)/4,by omega,h⟩

def price (r : ℕ) := r+2*((3*((r+1)/2)+1)/2)

theorem lowest_ten (r k : ℕ) :
    (∃ q, tally 3 3 2 r q ∧ r+2*q ≤ k) ↔ price r ≤ k := by
  simp only [exactTest 3 3 _ _ _ (by decide) (by decide),balance]
  unfold price
  constructor
  · rintro ⟨q,x,y⟩
    omega
  · intro h
    exact ⟨(3*((r+1)/2)+1)/2,by omega,h⟩

theorem integer_gap : (3:ℕ)*3*1 ≤ (3+3)*2*1 ∧ ¬tally 3 3 2 1 1 ∧ tally 3 3 2 1 2 := by
  rw [exactTest _ _ _ _ _ (by decide) (by decide),exactTest _ _ _ _ _ (by decide) (by decide)]
  unfold balance
  decide

theorem jump (j : ℕ) :
    price (4*j) = 10*j ∧ price (4*j+1) = 10*j+5 ∧
    price (4*j+2) = 10*j+6 ∧ price (4*j+3) = 10*j+9 := by
  unfold price
  omega

end RectCap
