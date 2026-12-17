module

public import TruncatedVariation

@[expose] public section

/-! Uniform matrix filtration: offsets add under matrix multiplication.
This captures the unique path through superdiagonals without enumerating
principal subsets or determinant permutations. -/
open Matrix
open scoped BigOperators

namespace IE28
noncomputable section

def upperBand {m : ℕ} (r : ℤ) (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j, (i.val : ℤ)+r < (j.val : ℤ) → A i j = 0

theorem upperBand_mul {m : ℕ} {r s : ℤ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : upperBand r A) (hB : upperBand s B) : upperBand (r+s) (A*B) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : (i.val : ℤ)+r < (a.val : ℤ)
  · rw [hA i a ha, zero_mul]
  · rw [hB a j (by omega), mul_zero]

theorem upperBand_one (m : ℕ) : upperBand 0 (1 : Matrix (Fin m) (Fin m) ℝ) := by
  intro i j h
  rw [Matrix.one_apply_ne]
  intro E
  rw [E] at h
  omega

theorem upperBand_pow {m : ℕ} {r : ℤ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : upperBand r A) (n : ℕ) : upperBand (n*r) (A^n) := by
  induction n with
  | zero => simpa using upperBand_one m
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact upperBand_mul ih hA

theorem upperBand_trace_zero {m : ℕ} {r : ℤ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hr : r < 0) (hA : upperBand r A) : trace A = 0 := by
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_eq_zero
  intro i _
  exact hA i i (by omega)

theorem upperBand_mul_edge {m : ℕ} {r s : ℤ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : upperBand r A) (hB : upperBand s B) (i j k : Fin m)
    (hk : (i.val : ℤ)+r = k.val) (hj : (k.val : ℤ)+s = j.val) :
    (A*B) i j = A i k * B k j := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
  intro a _ ha
  by_cases hu : (i.val : ℤ)+r < (a.val : ℤ)
  · rw [hA i a hu, zero_mul]
  · have hne : a.val ≠ k.val := fun h => ha (Fin.ext h)
    rw [hB a j (by omega), mul_zero]

theorem hessenberg_trace_vanish {m : ℕ} {A V : Matrix (Fin m) (Fin m) ℝ}
    (hA : upperBand 1 A) {ℓ k : ℕ} (hV : upperBand (1-(ℓ:ℤ)) V)
    (hk : k+1 < ℓ) : trace (V * A^k) = 0 := by
  apply upperBand_trace_zero _ (upperBand_mul hV (upperBand_pow hA k))
  omega

theorem hessenberg_superdiag_power {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : upperBand 1 A) (hS : ∀ i j : Fin m, i.val+1 = j.val → A i j = j.val)
    (k : ℕ) (i j : Fin m) (h : i.val+k = j.val) :
    (A^k) i j = (j.val.descFactorial k : ℝ) := by
  induction k generalizing i j with
  | zero =>
    have h' : i = j := Fin.ext (by omega)
    subst j
    simp
  | succ k ih =>
    let a : Fin m := ⟨i.val+k, by have := j.isLt; omega⟩
    have ha : a.val+1 = j.val := by dsimp [a]; omega
    have hb : (i.val : ℤ)+(k:ℤ)*1 = a.val := by dsimp [a]; ring
    have hc : (a.val : ℤ)+1 = j.val := by exact_mod_cast ha
    rw [pow_succ, upperBand_mul_edge (upperBand_pow hA k) hA i j a hb hc,
      ih i a rfl, hS a j ha]
    have hn : j.val.descFactorial (k+1) = j.val * a.val.descFactorial k := by
      nth_rewrite 1 [← ha]
      rw [Nat.succ_descFactorial_succ, ha]
    exact_mod_cast ((Nat.mul_comm (a.val.descFactorial k) j.val).trans hn.symm)

theorem hessenberg_trace_edge {m : ℕ} {A V : Matrix (Fin m) (Fin m) ℝ}
    (hA : upperBand 1 A) (hS : ∀ i j : Fin m, i.val+1 = j.val → A i j = j.val)
    {k : ℕ} (hV : upperBand (-(k:ℤ)) V) :
    trace (V * A^k) =
      ∑ j : Fin m, if h : j.val+k < m then
        V ⟨j.val+k,h⟩ j * ((j.val+k).descFactorial k : ℝ) else 0 := by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hp := upperBand_pow hA k
  simp only [mul_one] at hp
  by_cases ha : j.val+k < m
  · rw [dif_pos ha]
    let i : Fin m := ⟨j.val+k,ha⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [hessenberg_superdiag_power hA hS k j i rfl]
    · intro a _ hah
      have hh : a.val ≠ j.val+k := fun H => hah (Fin.ext H)
      by_cases hlt : a.val < j.val+k
      · rw [hV a j (by omega), zero_mul]
      · rw [hp j a (by omega), mul_zero]
  · rw [dif_neg ha]
    apply Finset.sum_eq_zero
    intro i _
    rw [hV i j (by have := i.isLt; omega), zero_mul]

#print axioms IE28.hessenberg_trace_vanish
#print axioms IE28.hessenberg_superdiag_power
#print axioms IE28.hessenberg_trace_edge

end
end IE28
