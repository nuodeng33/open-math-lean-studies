import RidgeWeights

namespace Ridge
open Polynomial Finset
noncomputable section

variable {v : ℤ} {m : ℕ}

theorem combine (q : ℤ) (n : ℕ) (hm : 1 < m) (hv : regular m v) :
    ∃ U : ℤ, regular m U ∧ ∃ w : ℕ → ℤ, ∀ P : ℚ[X], P.natDegree ≤ n →
      (U:ℚ) * n.factorial * P.coeff n =
        ∑ i ∈ range (n+1), (w i : ℚ) * P.eval (test v q m i) := by
  let s := range (n+1)
  let d := row v q m n
  let U := ∏ i ∈ s, d i
  have hu : regular m U := by
    intro p hp hd
    exact avoid_prod (Nat.prime_iff_prime_int.mp hp) _ _ (fun i _ => row_unit q n i hv p hp hd)
  have e : ∀ i ∈ s, ∃ k : ℤ, (n.factorial:ℚ) /
         (∏ j ∈ s.erase i, (ticks i-ticks j)) = k := fun _ hi => basis_pay hi
  choose! k hk using e
  let R := fun i => ∏ j ∈ s.erase i, d j
  refine ⟨U,hu,fun i => R i * k i,?_⟩
  intro P hd
  have e' : P.degree < #(range (n+1)) := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hd)
  have t := Lagrange.coeff_eq_sum (test_inj q n hm hv) e'
  rw [card_range,Nat.add_sub_cancel] at t
  rw [t,mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ∈ s := hi
  have hU : U = R i * d i := (Finset.prod_erase_mul s d hi').symm
  rw [factor,hU,Int.cast_mul,Int.cast_mul,mul_assoc,mul_assoc,
      mul_assoc (R i:ℚ),←mul_assoc (d i:ℚ)]
  exact congrArg (fun x : ℚ => R i * x) (single (scaler_nonzero hm (row_unit q n i hv))
      (hk i hi) (b := P.eval (test v q m i)))

end
end Ridge
