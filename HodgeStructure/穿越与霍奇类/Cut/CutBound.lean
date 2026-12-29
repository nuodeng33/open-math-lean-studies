import DyadMain

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop} {t : ℕ}

def SumBefore (P : Prop) (t : ℕ) (x : ι → ℕ → G) : Prop :=
  P → ∀ n < t, ∑ i, x i n = 0

structure Cap (P : Prop) (t : ℕ) (x : ι → ℕ → G) : Prop where
  chains : ∀ i, Chain (x i)
  start : SumBefore P t x
  zeroSet : Circuit P x
  obstruction : ∀ z, row x t z = 0 → ∀ i, (2:ℤ) ∣ z i

theorem descendRow (hx : ∀ i, Chain (x i)) (z : ι → ℤ) (n d : ℕ) :
    row x n z = (2:ℤ)^d • row x (n+d) z := by
  rw [←raiseRow hx z n d]
  unfold row
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [mul_comm,mul_smul]

theorem beyond (h : Cap P t x) {n : ℕ} (hn : t ≤ n) {z : ι → ℤ}
    (hz : row x n z = 0) : ∀ i, (2:ℤ) ∣ z i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  apply h.obstruction
  rw [descendRow h.chains z t d, hz, smul_zero]

theorem odd_or_even (hc : ∀ i, Chain (x i)) (hcirc : Circuit P x)
    {z : ι → ℤ} {n : ℕ} (hz : row x n z = 0) :
    (∀ i, (2:ℤ) ∣ z i) ∨ (P ∧ ∀ i, (2:ℤ) ∣ z i - 1) := by
  have hv : Live False x := ⟨hc,False.elim⟩
  have hk : row x 0 z = 0 := by rw [reduceRow hc z n,hz,smul_zero]
  rw [paritySum hv] at hk
  rcases hcirc _ hk with he|⟨he,hp⟩
  · left
    intro i
    have hi : i ∉ oddIndices z := by rw [he]; simp
    simp [oddIndices] at hi
    omega
  · refine .inr ⟨hp,fun i => ?_⟩
    have hi : i ∈ oddIndices z := by rw [he]; simp
    simp [oddIndices] at hi
    omega

end Dyad
