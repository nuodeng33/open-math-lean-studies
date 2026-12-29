module

public import RankCompetition.TR05.JetTerminalNetLastLengths

/-!
A constant passive sum changes the sign of the terminal rounding term when
it exceeds r-C. Both signs still give a strict inequality.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Window

variable {A B C r G H M R p u : ℕ}

variable {n k x y z m d : ℕ}

theorem forward (ha : 0 < A) (hH : A*(u+2) ≤ H) (hr : H ≤ r)
    (hc : H*d + A*M ≤ r*u) (hx : x < A) (hy : y < A)
    (hk : A*k+y = H+x) (hn : A*n+y = r+z) :
    k*d+M < n*(u+1) := by
  have h₁ : A*(u+1) ≤ r :=
    (Nat.mul_le_mul_left _ (by omega : u+1 ≤ u+2)).trans (hH.trans hr)
  have h₂ : 0 < H := (Nat.mul_pos ha (by omega : 0 < u+2)).trans_le hH
  have hd : A*d ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ h₂
    have h₃ : A*u ≤ H :=
      (Nat.mul_le_mul_left _ (by omega : u ≤ u+2)).trans hH
    have h₄ : H*d ≤ r*u := by omega
    nlinarith only [Nat.mul_le_mul_left A h₄, Nat.mul_le_mul_left r h₃]
  have hw : x*d+y*(u+1) < r+y*d := by
    by_cases he : d=0
    · subst d
      rw [mul_zero, mul_zero, zero_add, add_zero]
      exact (Nat.mul_lt_mul_of_pos_right hy (by omega : 0 < u+1)).trans_le h₁
    have ht : d-1+1=d := by omega
    rw [← ht] at hd ⊢
    exact Last.weighted hx hy h₁ hd
  apply Nat.lt_of_mul_lt_mul_left (a:=A)
  nlinarith only [hc,hw,congrArg (fun t => t*d) hk,
    congrArg (fun t => t*(u+1)) hn,Nat.zero_le (z*(u+1))]

theorem reverse (ha : 0 < A) (hH : A*(u+2) ≤ H) (hr : H ≤ r)
    (hc : A*M ≤ r*u+H*d) (hm : A*M = m*r)
    (hs : A*(m+1) ≤ H ∨ y=0) (hy : y < A)
    (hk : A*k+y = H+x) (hn : A*n+y = r+z) :
    M < n*(u+1)+k*d := by
  have h₀ : 0 < r := (Nat.mul_pos ha (by omega : 0 < u+2)).trans_le (hH.trans hr)
  by_cases h : A*(u+1+d) ≤ r ∨ y=0
  · have hw : y*(u+1+d) < r := by
      rcases h with h|h
      · exact (Nat.mul_lt_mul_of_pos_right hy (by omega)).trans_le h
      rw [h,zero_mul]
      exact h₀
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    nlinarith only [hc,hw,congrArg (fun t => t*d) hk,congrArg (fun t => t*(u+1)) hn,
      Nat.zero_le (z*(u+1)),Nat.zero_le (x*d)]
  have h₄ : r < A*(u+1+d) := lt_of_not_ge fun ht => h (.inl ht)
  have ht := hs.resolve_right (fun he => h (.inr he))
  rw [Nat.mul_succ] at ht
  have h₁ : m < n := Nat.lt_of_mul_lt_mul_left (by omega : A*m < A*n)
  have h₂ : m < k := Nat.lt_of_mul_lt_mul_left (by omega : A*m < A*k)
  have h₃ : M ≤ m*(u+1+d) := by
    apply Nat.le_of_mul_le_mul_left _ ha
    nlinarith only [hm,Nat.mul_le_mul_left m h₄.le]
  nlinarith only [h₃,Nat.mul_lt_mul_of_pos_right h₁ (by omega : 0 < u+1),
    Nat.mul_le_mul_right d h₂.le]

theorem strict (ha : 0 < A) (hH : A*(u+2) ≤ H) (hr : H ≤ r)
    (hc : H*p+A*M ≤ r*u+H*M) (hm : A*M = m*r)
    (hs : A*(m+1) ≤ H ∨ y=0) (hx : x < A) (hy : y < A)
    (hk : A*k+y = H+x) (hn : A*n+y = r+z) :
    k*p+M < n*(u+1)+k*M := by
  rcases le_total M p with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [mul_add] at hc
    have hh := forward ha hH hr (by omega : H*d+A*M ≤ r*u) hx hy hk hn
    rw [mul_add]
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    have h₁ : A*(p+d) ≤ r*u+H*d := by nlinarith only [hc]
    have hh := reverse ha hH hr h₁ hm hs hy hk hn
    rw [mul_add k]
    omega

end Window

end RankCompetition.TR05.Jet.Terminal
