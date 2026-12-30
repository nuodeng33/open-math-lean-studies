import TiltColumns

namespace TiltChoice
open Matrix Finset
noncomputable section
variable {n : ℕ} {M : ℤ} {Q : Matrix (Fin n) (Fin n) ℤ}

theorem leading (hm : M ≠ 0) (h : columnZero M Q) {i : Fin n}
    (hz : ∀ j k, k < i → Q j k = 0) (j : Fin n) : M ∣ Q j i := by
  rw [← pow_one M]
  apply cancel_power (a := i.val) hm
  rw [tail_zero h i j]
  apply dvd_neg.mpr
  apply Finset.dvd_sum
  intro k hk
  have hn := (mem_erase.mp hk).1
  by_cases hc : k < i
  · rw [hz j k hc,zero_mul]
    exact dvd_zero _
  exact dvd_mul_of_dvd_right (pow_dvd_pow M (by omega)) _

theorem leading_square (hm : M ≠ 0) (h : columnZero M Q)
    (hs : (atReal Q).IsSymm) {i : Fin n} (hz : ∀ j k, k < i → Q j k = 0) :
    M^2 ∣ Q i i := by
  apply cancel_power (a := i.val) hm
  rw [tail_zero h i i]
  apply dvd_neg.mpr
  apply Finset.dvd_sum
  intro k hk
  have hn := (mem_erase.mp hk).1
  by_cases hc : k < i
  · rw [hz i k hc,zero_mul]
    exact dvd_zero _
  rw [symmetry hs i k,show i.val+2 = 1+(i.val+1) by omega,pow_add,pow_one]
  exact mul_dvd_mul (leading hm h hz k) (pow_dvd_pow M (by omega))

theorem another (hm : M ≠ 0) (h : columnZero M Q)
    (hs : (atReal Q).IsSymm) (hp : ∀ z, 0 ≤ cost (atReal Q) z)
    {i : Fin n} (hi : 0 < Q i i) :
    ∃ j ∈ univ.erase i, 1 ≤ Q j j := by
  by_contra! hh
  have ha : Q i i * M^i.val ≠ 0 := mul_ne_zero hi.ne' (pow_ne_zero _ hm)
  apply ha
  rw [tail_zero h i i,neg_eq_zero]
  apply sum_eq_zero
  intro k hk
  have hv : Q k k = 0 := by have := int_nonneg hp k; have := hh k hk; omega
  rw [symmetry hs i k,int_row hs hp hv,zero_mul]

theorem trace_floor (hm : M ≠ 0) (hs : (atReal Q).IsSymm)
    (ha : Around (atReal Q) (radix n M)) (he : cost (atReal Q) (radix n M) = 0)
    (hn : Q ≠ 0) : M^2+1 ≤ Q.trace := by
  have hp := full_nonneg ha he
  obtain ⟨i,hi,hz⟩ := first_nonzero hs hp hn
  have h := to_integer hs ha he
  obtain ⟨j,hj,hg⟩ := another hm h hs hp hi
  change _ ≤ ∑ k, Q k k
  rw [← add_sum_erase univ (fun k => Q k k) (mem_univ i)]
  exact add_le_add (Int.le_of_dvd hi (leading_square hm h hs hz))
    (hg.trans (single_le_sum (f := fun k => Q k k) (fun k _ => int_nonneg hp k) hj))

theorem rigidity (hm : M ≠ 0) (hs : (atReal Q).IsSymm)
    (ha : Around (atReal Q) (radix n M)) (he : cost (atReal Q) (radix n M) = 0)
    (ht : Q.trace < M^2+1) : Q = 0 :=
  by_contra fun hn => ht.not_ge (trace_floor hm hs ha he hn)

end
end TiltChoice
