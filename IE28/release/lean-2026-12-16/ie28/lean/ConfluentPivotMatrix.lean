import HessenbergDifferential

/-! Canonical finite ordering and the exact offset of each coefficient p_l
in the actual confluent split matrix. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

def confluentIndex (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m+1) :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv

@[simp] theorem confluentIndex_left {m : ℕ} (i : Fin m) :
    (confluentIndex m (Sum.inl i)).val = i.val := rfl

@[simp] theorem confluentIndex_right {m : ℕ} (i : Unit) :
    (confluentIndex m (Sum.inr i)).val = m := by
  change m + (Equiv.ofUnique Unit (Fin 1) i).val = m
  rw [Subsingleton.elim (Equiv.ofUnique Unit (Fin 1) i) 0]
  exact Nat.add_zero _

def confluentOrdered {m : ℕ} (p : Fin m → ℝ) (t : ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  reindex (confluentIndex m) (confluentIndex m) (splitChartMatrix (0 : Fin m → ℝ) p t)

@[simp] theorem confluentOrdered_apply_idx {m : ℕ} (p : Fin m → ℝ) (t : ℝ) (i j : Fin m ⊕ Unit) :
    confluentOrdered p t (confluentIndex m i) (confluentIndex m j) =
      splitChartMatrix (0 : Fin m → ℝ) p t i j := by
  simp [confluentOrdered,Matrix.reindex_apply,Matrix.submatrix_apply]

def confluentPivot (m ℓ : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  fun i j => if i.val < m ∧ j.val < m ∧ i.val = j.val + (ℓ-1) then j.val else 0

theorem confluentPivot_band {m ℓ : ℕ} (_hℓ : 0 < ℓ) :
    upperBand (-((ℓ-1 : ℕ):ℤ)) (confluentPivot m ℓ) := by
  intro i j h
  apply if_neg
  rintro ⟨_,_,H⟩
  omega

private theorem companionPoly_single_add {m : ℕ} (p : Fin m → ℝ) (l : Fin m) (s : ℝ) (i j : Fin m) :
    companionPolynomial (0 : Fin m → ℝ) (p + Pi.single l s) i j =
      companionPolynomial 0 p i j + if i.val = j.val+l.val then s else 0 := by
  rw [companionPolynomial_zero_apply, companionPolynomial_zero_apply]
  have H (k : Fin m) : (if i.val = j.val+k.val then (p + (Pi.single l s : Fin m → ℝ)) k else 0) =
      (if i.val = j.val+k.val then p k else 0) + (if i.val = j.val+k.val then (Pi.single l s : Fin m → ℝ) k else 0) := by
    split <;> simp_all
  simp_rw [H]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]

theorem confluentOrdered_hessenberg {n : ℕ} (p : Fin (n+1) → ℝ) (t : ℝ) :
    upperBand 1 (confluentOrdered p t) := by
  intro i j hij
  obtain ⟨a,rfl⟩ := (confluentIndex (n+1)).surjective i
  obtain ⟨b,rfl⟩ := (confluentIndex (n+1)).surjective j
  rw [confluentOrdered_apply_idx]
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      simp only [confluentIndex_left] at hij
      exact splitChartMatrix_zero_hessenberg p t a b (by omega)
    | inr b =>
      rw [splitChartMatrix_zero_old_last, companionPolynomial_zero_lt p, zero_mul]
      simp only [confluentIndex_left,confluentIndex_right] at hij
      change a.val < n
      omega
  | inr a =>
    cases b with
    | inl b =>
      simp only [confluentIndex_right,confluentIndex_left] at hij
      have := b.isLt
      omega
    | inr b => simp only [confluentIndex_right] at hij; omega

theorem confluentOrdered_superdiag {n : ℕ} (p : Fin (n+1) → ℝ) (t : ℝ) (hp : p 0 = 1)
    (i j : Fin (n+2)) (h : i.val+1 = j.val) : confluentOrdered p t i j = j.val := by
  obtain ⟨a,rfl⟩ := (confluentIndex (n+1)).surjective i
  obtain ⟨b,rfl⟩ := (confluentIndex (n+1)).surjective j
  rw [confluentOrdered_apply_idx]
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      rw [splitChartMatrix_zero_superdiag p t a b (by exact h),hp,one_mul]
      rfl
    | inr b =>
      simp only [confluentIndex_left,confluentIndex_right] at h
      have ha : a = Fin.last n := Fin.ext (by dsimp; omega)
      rw [ha, splitChartMatrix_zero_old_last, companionPolynomial_zero_diag,hp,one_mul,
        confluentIndex_right, Nat.cast_add,Nat.cast_one]
  | inr a =>
    cases b with
    | inl b =>
      simp only [confluentIndex_right,confluentIndex_left] at h
      have := b.isLt
      omega
    | inr b => simp only [confluentIndex_right] at h; omega

open private IE28.finPredStay from ConfluentHessenberg in
theorem confluentOrdered_pivot_direction {n : ℕ} (p : Fin (n+1) → ℝ) (t s : ℝ)
    (l : Fin (n+1)) (hl : 0 < l.val) :
    confluentOrdered (p+Pi.single l s) t =
      confluentOrdered p t + s • confluentPivot (n+1) l.val := by
  ext i j : 1
  obtain ⟨a,rfl⟩ := (confluentIndex (n+1)).surjective i
  obtain ⟨b,rfl⟩ := (confluentIndex (n+1)).surjective j
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, confluentOrdered_apply_idx,
    confluentOrdered_apply_idx]
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      rw [splitChartMatrix_zero_old_old, splitChartMatrix_zero_old_old, companionPoly_single_add,
        companionPoly_single_add]
      have ha : a.val ≠ (Fin.last n).val+l.val := by have := a.isLt; simp; omega
      rw [if_neg ha, add_zero]
      simp only [confluentPivot,confluentIndex_left,a.isLt,b.isLt,true_and]
      by_cases hb : b.val = 0
      · simp [hb]
      · have H : a.val = (IE28.finPredStay b).val + l.val ↔ a.val = b.val+(l.val-1) := by
          dsimp [IE28.finPredStay]
          omega
        simp only [H]
        split <;> ring
    | inr b =>
      rw [splitChartMatrix_zero_old_last, splitChartMatrix_zero_old_last, companionPoly_single_add]
      have ha : a.val ≠ (Fin.last n).val+l.val := by have := a.isLt; simp; omega
      simp only [if_neg ha,add_zero,confluentPivot,confluentIndex_right,lt_self_iff_false,and_false,false_and,
        if_false,mul_zero]
  | inr a =>
    simp [splitChartMatrix,confluentPivot]

#print axioms IE28.confluentOrdered_hessenberg
#print axioms IE28.confluentOrdered_superdiag
#print axioms IE28.confluentOrdered_pivot_direction

end
end IE28
