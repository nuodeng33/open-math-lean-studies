module

public import LogRank.SpectrumCount

/-! Large ordered minor energy forces many distinct-index certificates and a lower bound on their order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] {M : Matrix X Y ℝ}

omit [Fintype X] [Fintype Y] in
theorem cap (hm : ∀ i j, |M i j| ≤ 1) (hk : 0 < k) (p : Choice X Y k) :
    value M p ^ 2 ≤ (k:ℝ)^k := by
  let N := M.submatrix p.2 p.1
  have he : ∑ i, ∑ j, N i j ^ 2 ≤ (k:ℝ)*k := by
    apply le_trans (b := ∑ _ : Fin k, ∑ _ : Fin k, (1:ℝ)^2)
    · apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hm _ _) _
    simp
  have hx : ∑ i, ∑ j, (N i j - (0 : Matrix (Fin k) (Fin k) ℝ) i j)^2 ≤ (k:ℝ)*k :=
    by simpa using he
  have h := weighted_squared_det_bound (q := 0) (ε := 0) hk (by omega) he (by simp) hx
  simpa [value,N] using h

theorem split_energy (hm : ∀ i j, |M i j| ≤ 1) (hk : 0 < k) (L : ℝ) :
    energy M k ≤ ((areaRoot X Y*L)^k)^2+(good M k L).card*(k:ℝ)^k := by
  rw [energy_eq,total]
  calc
    _ ≤ ∑ p : Choice X Y k, ((L^k)^2+if L^k < value M p then (k:ℝ)^k else 0) := by
      apply sum_le_sum
      intro p _
      split
      · exact (cap hm hk p).trans (le_add_of_nonneg_left (sq_nonneg _))
      next hn => exact (pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp hn) 2).trans (by simp)
    _ = _ := by
      rw [sum_add_distrib,← sum_filter]
      simp only [good,sum_const,card_univ,nsmul_eq_mul]

theorem size_lower (hm : ∀ i j, |M i j| ≤ 1) (hk : 0 < k) (hl : 0 ≤ L)
    (he : ((areaRoot X Y*L)^k)^2 < energy M k) : L^2 < k := by
  obtain ⟨p,hp⟩ := pick he
  have hu := (pow_lt_pow_left₀ hp (pow_nonneg hl k) (by decide : 2 ≠ 0)).trans_le
    (cap hm hk p)
  rw [← pow_mul,mul_comm k 2,pow_mul] at hu
  exact lt_of_not_ge (fun h => hu.not_ge (pow_le_pow_left₀ (by positivity) h _))

end LogRank.Spectrum
