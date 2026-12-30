import RidgeChoose

namespace Ridge
open Polynomial Finset
noncomputable section

def accepts (P : ℚ[X]) (v : ℚ) : Prop := ∃ z : ℤ, P.eval v = z

def observed (n m r : ℕ) (y : ℕ → ℚ) : Prop :=
  ∃ P : ℚ[X], P.natDegree ≤ n ∧ (m^n:ℕ)*(n.factorial * P.coeff n) = (r:ℚ) ∧
      ∀ i ∈ range (n+1), accepts P (y i)

def honestShape (n m r : ℕ) : Prop :=
  ∃ P : ℚ[X], P.natDegree ≤ n ∧ (m^n:ℕ)*(n.factorial * P.coeff n) = (r:ℚ) ∧
      ∀ z : ℤ, accepts P z

theorem attain {n m r : ℕ} (hr : m^n ∣ r) : honestShape n m r := by
  obtain ⟨a,rfl⟩ := hr
  refine ⟨C (a:ℚ) * choosePoly n,?_,?_,?_⟩
  · apply le_trans natDegree_mul_le
    rw [natDegree_C,zero_add]
    exact choose_degree n
  · rw [coeff_C_mul,mul_left_comm (n.factorial:ℚ),choose_top,mul_one,Nat.cast_mul]
  · intro z
    refine ⟨a*Ring.choose z n,?_⟩
    rw [eval_mul,eval_C,choose_value,Int.cast_mul,Int.cast_natCast]

theorem optimal {v q : ℤ} {n m r : ℕ}
    (hv : ∀ p : ℕ, p.Prime → p ∣ m → ¬(p : ℤ) ∣ v) :
    observed n m r (fun i => (perm v (m*q) i : ℚ)) ↔ m^n ∣ r := by
  constructor
  · rintro ⟨P,hd,he,ht⟩
    exact samples P hd he (fun p hp h => ⟨v,q,hv p hp h,ht⟩)
  · intro h
    obtain ⟨P,hd,he,ht⟩ := attain h
    exact ⟨P,hd,he,fun i _ => ht _⟩

theorem all_values (n m r : ℕ) : honestShape n m r ↔ m^n ∣ r := by
  refine ⟨?_,attain⟩
  rintro ⟨P,hd,hc,h⟩
  apply samples P hd hc
  intro p hp _
  exact ⟨1,0,fun e => (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_iff_dvd_one.mpr e),
    fun i _ => h _⟩

end
end Ridge
