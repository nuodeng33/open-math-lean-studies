module

public import LogRank.PaneFlowKeep
public import LogRank.PaneFlowScale

/-! A selected band has uniform covariance-scale tails after normalization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


namespace Band
variable [DecidableEq H] {K : ℕ} {x : Y → H → ℝ} {V U : Finset Y}
    (A : Spectrum x U) (j : ℕ)

def normalized (i : Y) : ↥(slice A j) → ℝ :=
  gain (weight A j) • ((incl A (slice A j))ᵀ *ᵥ x i)

theorem inhabited (hp : 0 < weight A j) : Nonempty (↥(slice A j)) := by
  have hh : 0 < ((slice A j).card:ℝ) := by
    by_contra! ht
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg ht (by positivity))
  apply Fintype.card_pos_iff.mp
  rw [Fintype.card_coe]
  exact_mod_cast hh

theorem unit (hK : 2^256 ≤ K) (hp : 1/(K:ℝ)^3000 ≤ weight A j)
    {i : Y} (hi : Fits A K j i) :
    normalized A j i ⬝ᵥ normalized A j i ≤ 1 := by
  rw [normalized,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  exact gain_unit (big hK) hp hi

theorem fixed (hK : 2^256 ≤ K) (hp : 1/(K:ℝ)^3000 ≤ weight A j)
    (hx : Steady K U x) (hu : V ⊆ U) (hc : (U.card:ℝ) ≤ V.card * (K:ℝ)^1202) :
    Tail K V (normalized A j) := by
  intro J _ D hd
  let L := D * (incl A (slice A j))ᵀ
  let b := avg U (fun i => test L (x i))
  have hk := big hK
  have hq := pos hk
  have hr : 0 < (Fintype.card (↥(slice A j)) : ℝ) := by
    have := inhabited A j (lt_of_lt_of_le (by positivity) hp)
    exact_mod_cast Fintype.card_pos (α := ↥(slice A j))
  have hm : weight A j = (Fintype.card (↥(slice A j)) : ℝ) * (1/(2:ℝ)^(j+1)) := by
    rw [weight,Fintype.card_coe]
  have hb : b ≤ 2 * (1/(2:ℝ)^(j+1)) * Angle.mass D :=
    measure_upper A _ D (fun i hi => (slice_bounds A hi).2)
  have hg := gain_test hk hp hr hm (Angle.mass_nn D) hb
  have hl : Contractive L := dim_compose hd (short A (slice A j)).trans
  apply le_trans _ (hx.pass hK L hl
     (le_rfl : 2*b + 1/(K:ℝ)^80000 ≤ 2*b + 1/(K:ℝ)^80000) hu hc)
  apply sum_le_sum
  intro i _
  have he : test D (normalized A j i) = (gain (weight A j))^2 * test L (x i) := by
    dsimp only [L]
    rw [normalized,test_mul,test,test,← mulVec_mulVec]
  rw [he]
  split
  · rename_i hv
    have hj : 2*b + 1/(K:ℝ)^80000 < test L (x i) := by
      by_contra! hb'
      exact hv.not_ge ((mul_le_mul_of_nonneg_left hb' (sq_nonneg _)).trans hg)
    rw [ite_eq_left hj]
  split <;> norm_num

end Band

end LogRank.PaneFlow
