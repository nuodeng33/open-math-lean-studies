import DyadUniversal

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop}

def row (x : ι → ℕ → G) (n : ℕ) (z : ι → ℤ) := ∑ i, z i • x i n

def Live (P : Prop) (x : ι → ℕ → G) : Prop :=
  (∀ i, Chain (x i)) ∧ (P → ∀ n, ∑ i, x i n = 0)

structure Test (P : Prop) (x : ι → ℕ → G) : Prop where
  live : Live P x
  kernel : ∀ z, row x 0 z = 0 → ∀ i j, (2:ℤ) ∣ z i - z j
  free : ¬P → ∀ z, row x 0 z = 0 → ∀ i, (2:ℤ) ∣ z i

theorem addRow (x : ι → ℕ → G) (n : ℕ) (z w : ι → ℤ) :
    row x n (z+w) = row x n z + row x n w := by
  simp [row,add_smul,Finset.sum_add_distrib]

theorem negRow (x : ι → ℕ → G) (n : ℕ) (z : ι → ℤ) :
    row x n (-z) = -row x n z := by
  simp [row, Finset.sum_neg_distrib]

theorem adjustRow {n : ℕ} (z : ι → ℤ) (b : ℤ) (h : ∑ i, x i n = 0) :
    row x n (fun i => z i - b) = row x n z := by
  simp [row,sub_smul, Finset.sum_sub_distrib,← Finset.smul_sum,h]

theorem raiseRow (hx : ∀ i, Chain (x i)) (z : ι → ℤ) (n d : ℕ) :
    row x (n+d) (fun i => z i * 2^d) = row x n z := by
  unfold row
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul,shift (hx i)]

theorem reduceRow (hx : ∀ i, Chain (x i)) (z : ι → ℤ) (n : ℕ) :
    row x 0 z = (2:ℤ)^n • row x n z := by
  rw [←raiseRow hx z 0 n,zero_add]
  unfold row
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [mul_comm,mul_smul]

theorem twiceRow (hy : ∀ i, Chain (y i)) (z : ι → ℤ) (n : ℕ) :
    row y (n+1) (fun i => 2*z i) = row y n z := by
  simpa only [pow_one,mul_comm] using raiseRow hy z n 1

theorem baseRow (hy : ∀ i, Chain (y i)) (z : ι → ℤ) :
    row y 0 (fun i => 2*z i) = 0 := by
  unfold row
  apply Finset.sum_eq_zero
  intro i _
  have hz : (2:ℤ) • y i 0 = 0 := by simpa only [two_smul] using (hy i).first
  dsimp only
  rw [mul_comm,mul_smul,hz,smul_zero]

end Dyad
