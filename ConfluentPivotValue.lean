module

public import ConfluentPivotMatrix

@[expose] public section

/-! The actual confluent triangular pivot for e_j, exactly
(-1)^(j-1) j! binom(m,j+1), in every relevant dimension.
Higher p's do not affect the corresponding derivative. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

private theorem shifted_hockey_stick (q r : ℕ) :
    (∑ k ∈ Finset.range r, (k+q).choose (q+1)) = (r+q).choose (q+2) := by
  induction r with
  | zero =>
    simp [Nat.choose_eq_zero_of_lt (show q < q+2 by omega)]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_add, Nat.choose_succ_succ', Nat.add_comm]

theorem falling_sum (m q : ℕ) (h : q ≤ m) :
    (∑ i : Fin (m+1), if i.val+q < m then ((i.val+q).descFactorial (q+1) : ℝ) else 0) =
      ((q+1).factorial * m.choose (q+2) : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => if k+q<m then ((k+q).descFactorial (q+1) : ℝ) else 0) (m+1)]
  have hh : Finset.range (m-q) ⊆ Finset.range (m+1) := by
    intro i hi
    simp only [Finset.mem_range] at *
    omega
  rw [← Finset.sum_subset hh (fun a ha hb => by
    simp only [Finset.mem_range] at ha hb
    exact if_neg (by omega))]
  have he : (∑ i ∈ Finset.range (m-q), if i+q<m then ((i+q).descFactorial (q+1) : ℝ) else 0) =
      ∑ i ∈ Finset.range (m-q), ((i+q).descFactorial (q+1) : ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    exact if_pos (by omega)
  rw [he]
  norm_cast
  simp_rw [Nat.descFactorial_eq_factorial_mul_choose]
  rw [← Finset.mul_sum, shifted_hockey_stick, Nat.sub_add_cancel h]

theorem confluentPivot_trace {n : ℕ} (p : Fin (n+1) → ℝ) (t : ℝ) (hp : p 0 = 1) (q : ℕ) (hq : q ≤ n+1) :
    trace (confluentPivot (n+1) (q+1) * confluentOrdered p t ^ q) =
      ((q+1).factorial * (n+1).choose (q+2) : ℕ) := by
  have hband : upperBand (-(q:ℤ)) (confluentPivot (n+1) (q+1)) := by
    simpa only [Nat.add_sub_cancel] using confluentPivot_band (m := n+1) (ℓ := q+1) (Nat.succ_pos q)
  rw [hessenberg_trace_edge (confluentOrdered_hessenberg p t) (confluentOrdered_superdiag p t hp) hband,
    ← falling_sum (n+1) q hq]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h₁ : j.val+q < n+1
  · have h₂ : j.val+q < n+2 := by omega
    have h₃ : j.val < n+1 := by omega
    simp only [dif_pos h₂, confluentPivot, Nat.add_sub_cancel, h₁,h₃,true_and,if_true]
    rw [Nat.descFactorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
  · by_cases h₂ : j.val+q < n+2
    · rw [dif_pos h₂, if_neg h₁]
      simp [confluentPivot,h₁]
    · rw [dif_neg h₂, if_neg h₁]

theorem confluent_pivot_derivative {n : ℕ} (p : Fin (n+1) → ℝ) (t : ℝ) (hp : p 0 = 1)
    (l : Fin (n+1)) (hl : 0 < l.val) :
    HasDerivAt (fun s : ℝ => plusCoefficient (confluentOrdered (p+Pi.single l s) t) l.val)
      ((-1 : ℝ)^(l.val-1) * (l.val.factorial * (n+1).choose (l.val+1) : ℕ)) 0 := by
  have hq : l.val-1 ≤ n+1 := by have := l.isLt; omega
  have hL : l.val-1+1 = l.val := Nat.sub_add_cancel hl
  have hTrace := confluentPivot_trace p t hp (l.val-1) hq
  rw [hL, show l.val-1+2 = l.val+1 from by omega] at hTrace
  have G : HasDerivAt (fun s : ℝ =>
      plusCoefficient (confluentOrdered p t + s • confluentPivot (n+1) l.val) l.val)
      ((-1 : ℝ)^(l.val-1) * trace (confluentPivot (n+1) l.val *
        confluentOrdered p t ^ (l.val-1))) 0 := by
    exact hL ▸ hessenberg_pivot_directional (A := confluentOrdered p t)
      (V := confluentPivot (n+1) l.val) (l.val-1) (confluentOrdered_hessenberg p t) (confluentPivot_band hl)
  simpa only [confluentOrdered_pivot_direction p t _ l hl, hTrace] using G

theorem confluent_higher_derivative_zero {n : ℕ} (p : Fin (n+1) → ℝ) (t : ℝ)
    (l : Fin (n+1)) (q : ℕ) (hl : q+1 < l.val) :
    HasDerivAt (fun s : ℝ => plusCoefficient (confluentOrdered (p+Pi.single l s) t) (q+1)) 0 0 := by
  have hl' : 0 < l.val := by omega
  have hV := confluentPivot_band (m := n+1) hl'
  have hV' : upperBand (-(q:ℤ)) (confluentPivot (n+1) l.val) := by
    intro i j h
    exact hV i j (by omega)
  have hT := upperBand_trace_zero (r := -((l.val-1 : ℕ):ℤ)+(q:ℤ)*1)
    (by omega) (upperBand_mul hV (upperBand_pow (confluentOrdered_hessenberg p t) q))
  have H := hessenberg_pivot_directional q (confluentOrdered_hessenberg p t) hV'
  rw [hT,mul_zero] at H
  simpa only [confluentOrdered_pivot_direction p t _ l hl'] using H

#print axioms IE28.confluent_pivot_derivative
#print axioms IE28.confluent_higher_derivative_zero

end
end IE28
