import RidgeFewer

namespace Ridge
open Polynomial Finset
noncomputable section

def test (v q : ℤ) (m : ℕ) (i : ℕ) : ℚ := perm v (m*q) i

def slope (v q : ℤ) (m : ℕ) (i j : ℕ) : ℤ := v+m*(q*((i:ℤ)+j))

def row (v q : ℤ) (m n : ℕ) (i : ℕ) : ℤ :=
  ∏ j ∈ (range (n+1)).erase i, slope v q m i j

def regular (m : ℕ) (a : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → ¬(p:ℤ) ∣ a

variable {v q : ℤ} {m n : ℕ}

theorem factor (v q : ℤ) (m n i : ℕ) :
    ∏ j ∈ (range (n+1)).erase i, (test v q m i - test v q m j) =
      (∏ j ∈ (range (n+1)).erase i, (ticks i-ticks j)) * (row v q m n i : ℚ) := by
  rw [row,Int.cast_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  unfold test perm ticks slope
  push_cast
  ring

theorem row_unit (q : ℤ) (n i : ℕ) (hv : regular m v) :
    regular m (row v q m n i) := by
  intro p hp hd
  apply avoid_prod (Nat.prime_iff_prime_int.mp hp)
  intro j _
  have hm : (p:ℤ) ∣ (m:ℤ) := by exact_mod_cast hd
  exact transfer_unit (hv _ hp hd) (dvd_mul_of_dvd_left hm _)

theorem scaler_nonzero (hm : 1 < m) (hv : regular m v) : v ≠ 0 := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hm)
  exact fun he => hv p hp hd (he ▸ dvd_zero _)

theorem test_inj (q : ℤ) (n : ℕ) (hm : 1 < m) (hv : regular m v) :
    Set.InjOn (test v q m) (range (n+1)) := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hm)
  have hm' : (p:ℤ) ∣ (m:ℤ) := by exact_mod_cast hd
  exact distinct (visible (q:=q) hm' (hv _ hp hd) n)

theorem single {d k : ℤ} {A b : ℚ} (hd : d ≠ 0)
    (hk : (n.factorial:ℚ) / A = k) :
    (d:ℚ) * n.factorial * (b/(A*d)) = k*b := by
  have he : (d:ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  rw [←hk,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  calc
    _ = ((d:ℚ)*(d:ℚ)⁻¹) * ((n.factorial:ℚ)*A⁻¹*b) := by ring
    _ = _ := by rw [mul_inv_cancel₀ he,one_mul]

end
end Ridge
