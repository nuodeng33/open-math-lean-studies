import ShiftedMark
import ConfluentPivotValue

/-! Transfer the triangular-pivot argument to §3's genuinely different
Euler operator g(J)(1+(1+y)∂y), without assuming it equals the §2 chart. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

def shiftedCollision {m : ℕ} (g : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  companionPolynomial 0 g * shiftedEuler

def shiftedDirection (m q : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  ((nodeCompanion (0 : Fin m → ℝ))^q)*shiftedEuler

theorem shiftedEuler_band {m : ℕ} : upperBand 1 (shiftedEuler : Matrix (Fin m) (Fin m) ℝ) := by
  intro i j h
  have hi : i.val < j.val := by omega
  have hEq : i ≠ j := by intro h' ; subst j; omega
  have h₁ : i.val ≠ j.val-1 := by omega
  have h₂ : i.val ≠ j.val-1+1 := by omega
  simp [shiftedEuler,weightedShift,Matrix.one_apply_ne hEq,h₁,h₂]

theorem shiftedEuler_superdiag {m : ℕ} (i j : Fin m) (h : i.val+1=j.val) :
    (shiftedEuler : Matrix (Fin m) (Fin m) ℝ) i j = j.val := by
  have hEq : i ≠ j := by intro h' ; subst j; omega
  have h₁ : i.val = j.val-1+0 := by omega
  simp [shiftedEuler,weightedShift,Matrix.one_apply_ne hEq,h₁]

theorem companionPolynomial_lower {m : ℕ} (g : Fin m → ℝ) :
    upperBand 0 (companionPolynomial 0 g) := by
  intro i j h
  exact companionPolynomial_zero_lt g (by change i.val < j.val; omega)

theorem shiftedCollision_band {m : ℕ} (g : Fin m → ℝ) :
    upperBand 1 (shiftedCollision g) := by
  simpa using upperBand_mul (companionPolynomial_lower g) (shiftedEuler_band (m := m))

theorem shiftedCollision_superdiag {n : ℕ} (g : Fin (n+1) → ℝ) (h0 : g 0 = 1)
    (i j : Fin (n+1)) (h : i.val+1 = j.val) :
    shiftedCollision g i j = j.val := by
  have hh : (i.val : ℤ)+1 = j.val := by exact_mod_cast h
  rw [shiftedCollision,upperBand_mul_edge (companionPolynomial_lower g) shiftedEuler_band i j i
    (by simp) hh,companionPolynomial_zero_diag,h0,shiftedEuler_superdiag i j h,one_mul]

theorem shiftedDirection_band {m q : ℕ} :
    upperBand (1-(q : ℤ)) (shiftedDirection m q) := by
  have h : upperBand (-(q : ℤ)) (nodeCompanion (0 : Fin m → ℝ)^q) := by
    intro i j hi
    rw [nodeCompanion_zero_power,if_neg (by omega)]
  rw [sub_eq_add_neg,add_comm (1 : ℤ)]
  exact upperBand_mul h (shiftedEuler_band (m := m))

theorem shiftedDirection_edge {m q : ℕ} (j : Fin m) (h : j.val+q < m) :
    shiftedDirection m (q+1) ⟨j.val+q,h⟩ j = j.val := by
  let i : Fin m := ⟨j.val+q,h⟩
  have hB : upperBand (-((q+1 : ℕ):ℤ)) ((nodeCompanion (0 : Fin m → ℝ))^(q+1)) := by
    intro a b hab
    rw [nodeCompanion_zero_power,if_neg (by omega)]
  change shiftedDirection m (q+1) i j = _
  by_cases hj : j.val = 0
  · rw [hj,Nat.cast_zero,shiftedDirection,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [nodeCompanion_zero_power,if_neg (by dsimp [i]; omega),zero_mul]
  · let k : Fin m := ⟨j.val-1,(Nat.sub_le _ _).trans_lt j.isLt⟩
    have h₁ : (i.val : ℤ) + (-((q+1 : ℕ):ℤ)) = k.val := by dsimp [i,k]; omega
    have h₂ : (k.val : ℤ)+1 = j.val := by dsimp [k]; omega
    have h₃ : i.val = k.val+ (q+1) := by dsimp [i,k]; omega
    rw [shiftedDirection,upperBand_mul_edge hB shiftedEuler_band i j k h₁ h₂,
      nodeCompanion_zero_power,if_pos h₃,one_mul,shiftedEuler_superdiag k j (by exact_mod_cast h₂)]

open private IE28.companionPoly_single_add from ConfluentPivotMatrix in
theorem shiftedCollision_add_direction {m : ℕ} (g : Fin m → ℝ) (l : Fin m) (s : ℝ) :
    shiftedCollision (g+Pi.single l s) = shiftedCollision g + s • shiftedDirection m l.val := by
  have H : companionPolynomial (0 : Fin m → ℝ) (g+Pi.single l s) =
      companionPolynomial 0 g + s • nodeCompanion (0 : Fin m → ℝ)^l.val := by
    ext i j : 1
    rw [IE28.companionPoly_single_add,Matrix.add_apply,Matrix.smul_apply,nodeCompanion_zero_power]
    split <;> simp
  simp [shiftedCollision,shiftedDirection,H,Matrix.add_mul]

open private IE28.falling_sum from ConfluentPivotValue in
theorem shiftedCollision_pivot_trace {n : ℕ} (g : Fin (n+1) → ℝ) (h0 : g 0 = 1)
    {q : ℕ} (hq : q ≤ n+1) :
    trace (shiftedDirection (n+1) (q+1)*shiftedCollision g ^ q) =
      ((q+1).factorial * (n+1).choose (q+2) : ℕ) := by
  have H : upperBand (-(q : ℤ)) (shiftedDirection (n+1) (q+1)) := by
    simpa [Nat.cast_succ] using (shiftedDirection_band (m := n+1) (q := q+1))
  rw [hessenberg_trace_edge (shiftedCollision_band g) (shiftedCollision_superdiag g h0) H]
  have hF := IE28.falling_sum (n+1) q hq
  rw [Fin.sum_univ_castSucc] at hF
  simp only [Fin.coe_castSucc,Fin.val_last,show ¬ n+1+q<n+1 by omega,if_false,add_zero] at hF
  rw [← hF]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val+q<n+1
  · rw [dif_pos hj,if_pos hj,shiftedDirection_edge j hj]
    rw [Nat.descFactorial_succ,Nat.add_sub_cancel,Nat.cast_mul]
  · rw [dif_neg hj,if_neg hj]

theorem shiftedCollision_pivot_derivative {n : ℕ} (g : Fin (n+1) → ℝ) (h0 : g 0 = 1)
    (l : Fin (n+1)) (hl : 0 < l.val) :
    HasDerivAt (fun s : ℝ => plusCoefficient (shiftedCollision (g+Pi.single l s)) l.val)
      ((-1 : ℝ)^(l.val-1) * (l.val.factorial * (n+1).choose (l.val+1) : ℕ)) 0 := by
  have he : l.val-1+1=l.val := by omega
  have hD : upperBand (-((l.val-1 : ℕ):ℤ)) (shiftedDirection (n+1) l.val) := by
    rw [← he] at *
    simpa [Nat.cast_succ] using (shiftedDirection_band (m := n+1) (q := l.val-1+1))
  have H := hessenberg_pivot_directional (l.val-1) (shiftedCollision_band g) hD
  have ht := shiftedCollision_pivot_trace g h0 (q := l.val-1) (by have := l.isLt; omega)
  rw [he,show l.val-1+2=l.val+1 by omega] at ht
  rw [he,ht] at H
  simpa only [shiftedCollision_add_direction] using H

#print axioms IE28.shiftedCollision_pivot_derivative

end
end IE28
