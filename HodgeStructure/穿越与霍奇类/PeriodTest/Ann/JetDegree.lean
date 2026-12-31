import JetRows

/-! Degree-zero determinants and restoration of the unavailable rows. -/
namespace SecondJet
open Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem fixedDet (d : ℕ) (e : ι → ℕ)
    (sum : (∑ _ : ι, d) = (∑ i, e i) + ∑ i, e i)
    (ε : R →+* R) (B : Matrix ι ι R)
    (neg : ∀ i j, e i + e j < d → B i j = 0)
    (fix : ∀ i j, e i + e j = d → ε (B i j) = B i j) :
    ε B.det = B.det := by
  rw [Matrix.det_apply', map_sum]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [map_mul, map_intCast]
  by_cases H : ∀ i, d ≤ e i + e (σ i)
  · rw [map_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ fix (σ i) i ((add_comm _ _).trans
      (allEqual d e sum σ H i))
  · obtain ⟨i, hi⟩ := not_forall.mp H
    have hzero : (∏ j, B (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
      (neg (σ i) i (by omega))
    rw [hzero, map_zero]

def fillRows (d : ℕ) (e : ι → ℕ) (σ : Equiv.Perm ι) (B : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if e i + 1 < d then B i j else if σ i = j then 1 else 0

def fillCols (e : ι → ℕ) (σ : Equiv.Perm ι) (W D : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if e i = 1 then D (σ.symm i) j else W i j

theorem restored (d : ℕ) (e : ι → ℕ) (bd : ∀ i, e i < d)
    (D B W : Matrix ι ι R) (neg : ∀ i j, e i + e j < d → B i j = 0)
    (row : ∀ i, e i + 1 < d → ∀ j, D i j = (B * W) i j)
    (σ : Equiv.Perm ι) (matchdeg : ∀ i, e i + e (σ i) = d) :
    fillRows d e σ B * fillCols e σ W D = D := by
  ext i k
  rw [Matrix.mul_apply]
  by_cases hi : e i + 1 < d
  · rw [row i hi k, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : e j = 1
    · simp [fillRows, hi, neg i j (by omega)]
    · simp [fillRows, fillCols, hi, hj]
  · have he : e (σ i) = 1 := by
      have := matchdeg i
      have := bd i
      omega
    rw [Finset.sum_eq_single (σ i)]
    · simp [fillRows, fillCols, hi, he]
    · intro j _ hj
      simp [fillRows, hi, Ne.symm hj]
    · simp

theorem restoredUnit (d : ℕ) (e : ι → ℕ) (bd : ∀ i, e i < d)
    (sum : (∑ _ : ι, d) = (∑ i, e i) + ∑ i, e i)
    (ε : R →+* R) (unit : ∀ r, ε r = r → r ≠ 0 → IsUnit r)
    (D B W : Matrix ι ι R) (hD : D.det ≠ 0)
    (neg : ∀ i j, e i + e j < d → B i j = 0)
    (fix : ∀ i j, e i + e j = d → ε (B i j) = B i j)
    (row : ∀ i, e i + 1 < d → ∀ j, D i j = (B * W) i j)
    (σ : Equiv.Perm ι) (matchdeg : ∀ i, e i + e (σ i) = d) :
    IsUnit (fillRows d e σ B).det := by
  apply unit
  · apply fixedDet d e sum
    · intro i j h
      have hne : σ i ≠ j := by
        intro he
        subst j
        exact ne_of_lt h (matchdeg i)
      simp [fillRows, hne, neg i j h]
    · intro i j h
      by_cases hi : e i + 1 < d
      · simp [fillRows, hi, fix i j h]
      · by_cases hij : σ i = j <;> simp [fillRows, hi, hij]
  · intro hz
    apply hD
    rw [← restored d e bd D B W neg row σ matchdeg, Matrix.det_mul, hz, zero_mul]

end SecondJet
