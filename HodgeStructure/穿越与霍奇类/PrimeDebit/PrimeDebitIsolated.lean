import PrimeDebitWeights

namespace PrimeDebit

def canExtend (p r a m j : ℕ) : Prop :=
    m*p ≤ j + m*(1 + (a*r)%p + (a*(p+1-r))%p)

theorem single {p r a m j : ℕ} (h : Hit p r a)
    (t : canExtend p r a m j) : m*(p-1-a) ≤ j := by
  obtain ⟨_,_,_,_,_,w⟩ := h
  have e : 1+(a*r)%p+(a*(p+1-r))%p = 1+a := by omega
  unfold canExtend at t
  rw [e] at t
  rw [Nat.sub_sub, Nat.mul_sub]
  omega

theorem margin {p r a m j k : ℕ} (h : Hit p r a) (hm : 0 < m)
    (t : canExtend p r a m j) (u : canExtend p r a m k) :
    m*(p-3) < j+k := by
  have a₁ := single h t
  have a₂ := single h u
  have hb : p-3 < (p-1-a)+(p-1-a) := by
    have e := h.2.1
    have e' := h.1
    omega
  have high := Nat.mul_lt_mul_of_pos_left hb hm
  rw [Nat.mul_add] at high
  omega

variable {F : Type*} [Field F]

theorem supply {p : ℕ} (hp : p.Prime) (lo : 5 ≤ p) (hi : p-1 ≤ 21)
    {z : F} (ne : z ≠ 0) (h₂ : z^2 ≠ 1) (h₆ : z^6 ≠ 1)
    (xs : List ℕ) (norm : ∀ r ∈ xs, 2 ≤ r ∧ 2*r ≤ p+1)
    (tr : Common xs → leftSide z = (xs.length:F))
    (tr' : Common xs → leftSide (z^2) = (xs.length:F)) :
    ∃ r ∈ xs, ∃ a, Hit p r a ∧
      ∀ m : ℕ, 0 < m → ¬ ∃ j k, canExtend p r a m j ∧
       canExtend p r a m k ∧ j+k ≤ m*(p-3) := by
  obtain ⟨r,hr,hn⟩ := another ne h₂ h₆ xs tr tr'
  obtain ⟨ra,rb⟩ := norm r hr
  obtain ⟨a,_,h⟩ := result (listed hp lo hi) (by omega) rb
  refine ⟨r,hr,a,h,?_⟩
  rintro m hm ⟨j,k,l,w,b⟩
  exact Nat.not_le.mpr (margin h hm l w) b

end PrimeDebit
