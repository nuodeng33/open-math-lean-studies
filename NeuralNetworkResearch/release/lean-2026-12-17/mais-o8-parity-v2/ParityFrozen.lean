import ParityLight

noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real

variable {η M₀ K W k M s σ T : ℝ} {Y : ℕ → State} {i j l r : ℕ} {S X : State}

theorem flat_drive (h : Flat σ M s Y l r) (he : 0 < η) (hy : motion η Y)
    (hi : l ≤ i) (hi' : i < r) (hj : l ≤ j) (hj' : j < r)
    (hM : 0 < M) (hu : 2000000*η*M^2*(meter Y r-meter Y l) ≤ σ) (v : Site) :
    |drive (a (Y j)) (inputZ (Y j) v) - drive (a (Y i)) (inputZ (Y i) v)| ≤ 5*σ*M := by
  have ht := sub_nonneg.mpr (meter_mono Y (hi.trans hi'.le))
  have hv := (inputZ_close _ _ _).trans (h.travel2 he hy hj hj'.le hi hi'.le v)
  have hw : a (Y i)^2 ≤ M^2 := by
    rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (h.band i hi hi').2.2 2
  apply le_trans (drive_close _ _ _ _)
  linarith only [h.near j i hj hj' hi hi',mul_le_mul hw hv (abs_nonneg _) (sq_nonneg _),
    mul_le_mul_of_nonneg_right hu hM.le]

theorem work_add (S U V X : State) : work S U X - work S U V = work S V X := by
  unfold work
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem work_self (S U : State) : work S U U = 0 := by simp [work]

theorem work_cap (he : 0 < η) (hs : 0 ≤ σ) (hm : 0 < M) (ha : |a S| ≤ M)
    (hv : ∀ v : Site, |drive (a X) (inputZ X v) - drive (a S) (inputZ S v)| ≤ 5*σ*M) :
    work X S (update L eps η S) - J η S ≤ 10000000*σ*η*M^2*R S := by
  let B := 5*σ*M * (2000000*τ η S)
  apply le_trans (b:=B)
  · have hh : B = ∑ i : Site, weight eps i * B := by
      rw [←sum_mul,total_weight (by decide : 0<L),one_mul]
    rw [hh,J,work,work,←sum_sub_distrib]
    apply sum_le_sum
    intro v _
    rw [←sub_mul,←mul_sub,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (weight_pos input.2.2.1 input.2.2.2.1.le v).le
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    have hn : 0 ≤ 5*σ*M := mul_nonneg (mul_nonneg (by norm_num) hs) hm.le
    exact mul_le_mul (hv v) (inputZ_move he S v) (abs_nonneg _) hn
  · unfold B τ
    have hn : 0 ≤ σ*η*M := by positivity
    linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hn (R_nn S))]

theorem frozen (h : Flat σ M s Y l r) (he : 0 < η) (hy : motion η Y)
    (hj : l ≤ j) (hj' : j < r) (hM : 0 < M) (hs : 0 < σ)
    (hu : 2000000*η*M^2*(meter Y r-meter Y l) ≤ σ) :
    work (Y j) (Y l) (Y r) ≤ running (J η) Y r-running (J η) Y l +
      10000000*σ*η*M^2*(meter Y r-meter Y l) := by
  let F := fun n => running (J η) Y n + 10000000*σ*η*M^2*meter Y n
  have hh : work (Y j) (Y l) (Y r) - work (Y j) (Y l) (Y l) ≤ F r-F l := by
    apply chain_le (f:=fun n => work (Y j) (Y l) (Y n)) (hj.trans hj'.le)
    intro i hi hi'
    unfold F
    rw [work_add,add_sub_add_comm,←mul_sub,meter_inc,running_step,hy i]
    linarith only [work_cap he hs.le hM (h.band i hi hi').2.2 (flat_drive h he hy hi hi' hj hj' hM hu)]
  rwa [work_self,sub_zero,show F r-F l=running (J η) Y r-running (J η) Y l +
    10000000*σ*η*M^2*(meter Y r-meter Y l) by unfold F;ring] at hh

end MAIS.CoinLine.Parity
