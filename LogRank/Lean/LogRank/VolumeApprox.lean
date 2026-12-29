module

public import LogRank.VolumeResidual
public import LogRank.RealMenuFree

/-! Convert a real approximation of the bit matrix into a bound on the nuclear norm of the sign matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


variable [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} {g : X → Y → Bool} {δ : ℝ}

theorem entry (h : ∀ i j, |M i j| ≤ δ) (hd : 0 ≤ δ) :
    √(mass M) ≤ δ*areaRoot X Y := by
  apply (sqrt_le_iff.mpr ⟨by unfold areaRoot;positivity,?_⟩)
  rw [mass_sum,mul_pow,areaRoot,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : X, ∑ _ : Y, δ^2 := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_univ];ring

def price (r q : ℕ) (δ : ℝ) := √((q:ℝ)+1) + √((r:ℝ)+1)*(2*δ)

theorem approx (hr : (commMatrix g).rank ≤ r) (hq : M.rank ≤ q)
    (hd : 0 ≤ δ) (he : ∀ i j, |bitMatrix g i j - M i j| ≤ δ) :
    nuclear (Paths.signed g) ≤ areaRoot X Y * price r q δ := by
  classical
  let J := vecMulVec (fun _ : X => (1:ℝ)) (fun _ : Y => 1)
  let N := J - diagonal (fun _ : X => (2:ℝ)) * M
  have hn : N.rank ≤ q+1 := (rank_sub _ _).trans
    ((Nat.add_le_add (rank_vecMulVec_le _ _) ((rank_mul_le_right _ _).trans hq)).trans_eq
      (add_comm _ _))
  have h : ∀ i j, |(Paths.signed g - N) i j| ≤ 2*δ := by
    intro i j
    have hm : (Paths.signed g - N) i j = -2 * (bitMatrix g i j - M i j) := by
      cases hx : g i j <;> simp [N,J,Paths.signed,diagonal_mul,vecMulVec_apply,hx]
      ring
    rw [hm,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (he i j) (by norm_num)
  have hg : ∀ i j, |Paths.signed g i j| ≤ 1 := by
    intro i j
    cases ht : g i j <;> simp [Paths.signed,ht]
  apply (approximate _ _ ((Paths.signed_rank _).trans (Nat.add_le_add_right hr 1)) hn).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (entry hg zero_le_one) (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left (entry h (by positivity)) (sqrt_nonneg _))).trans
  unfold price
  push_cast
  exact le_of_eq (by ring)

end LogRank.Volume
