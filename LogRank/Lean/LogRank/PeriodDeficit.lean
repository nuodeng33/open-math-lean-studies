module

public import LogRank.PeriodVolume

/-! Many independent sign columns cannot all stay short after repeated contractions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

open Module
variable {h m c L : ℕ} {v : Y → Fin h → ℝ} {B S : Finset Y}
  {M : Matrix (Fin h) (Fin h) ℝ}

theorem cooling (h L : ℕ) :
    ((2:ℝ)^(8*L))^2 * ((5/8:ℝ)^(32*L) * h) ≤ h := by
  rw [← mul_assoc,← pow_mul,show 8*L*2 = 16*L by ring,
    show 32*L = 2*(16*L) by ring,pow_mul (5/8:ℝ) 2,← mul_pow]
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))

omit [Fintype Y] in
theorem sign_size (hv : ∀ y ∈ B, ∀ i, (v y i)^2 = 1) (y : Y) (hy : y ∈ B) :
    en (v y) = h := by
  rw [en_sum]
  simp [hv y hy]

theorem deficit (hh : 0 < h) (hl : h < 2^L) (hv : ∀ y ∈ B, ∀ i, (v y i)^2 = 1)
    (hd : dimension v B = h) (hs : S ⊆ B) (hm : Contractive M)
    (hk : 8*k ≤ 32*L*h) (hdet : |M.det| * 2^k = 1)
    (he : ∀ y ∈ S, en (M *ᵥ v y) ≤ (5/8:ℝ)^(32*L) * h) :
    4 * dimension v S < 3*h := by
  by_contra! hu
  obtain ⟨a,Q,ha,hq,hc,hn⟩ := selection hs hd
  let A := Matrix.of fun j k => v (a k) j
  have hz := integer_volume A (fun i j => hv _ (ha j) i) hn
  have hl₁ (j) : en (M *ᵥ A.col j) ≤ h :=
    (hm (v (a j))).trans_eq (sign_size hv _ (ha j))
  have hl₂ (j) (hj : j ∈ Q) : en ((2:ℝ)^(8*L) • (M *ᵥ A.col j)) ≤ h := by
    rw [scaled]
    exact (mul_le_mul_of_nonneg_left (he _ (hq j hj)) (by positivity)).trans (cooling h L)
  have ht : k + 2*L*h ≤ 8*L*Q.card := by
    have hp := Nat.mul_le_mul_left (2*L) ((show 3*h ≤ 4*Q.card by omega))
    nlinarith only [hk,hp]
  apply (not_le_of_gt (reweight hh hl A Q hl₁ hl₂))
  calc
    _ = |M.det| * 2^(k+2*L*h) := by rw [pow_add,← mul_assoc,hdet,one_mul]
    _ ≤ _ := mul_le_mul (le_mul_of_one_le_right (abs_nonneg _) hz)
      (pow_le_pow_right₀ (by norm_num) ht) (by positivity) (by positivity)

end LogRank.Periods
