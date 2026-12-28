module

public import LogRank.RelativeAtom

/-! A single product earns at least the positive part of its
drop from independence. The two means may vanish. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

theorem avg_const (hw : Paths.Mass w) (c : ℝ) : avg w (fun _ => c) = c := by
  unfold avg
  rw [← sum_mul,hw.2,one_mul]

theorem avg_plus (w s t : I → ℝ) :
    avg w (fun i => s i + t i) = avg w s + avg w t := by
  simp [avg,mul_add,sum_add_distrib]

theorem avg_minus (w s t : I → ℝ) :
    avg w (fun i => s i - t i) = avg w s - avg w t := by
  simp [avg,mul_sub,sum_sub_distrib]

theorem avg_scale (w s : I → ℝ) (a : ℝ) : avg w (fun i => a*s i) = a*avg w s := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem avg_right (w s : I → ℝ) (a : ℝ) : avg w (fun i => s i*a) = avg w s*a := by
  simp only [avg,sum_mul,mul_assoc]

theorem avg_nn (hw : Paths.Mass w) (hs : ∀ i, 0 ≤ s i) : 0 ≤ avg w s :=
  sum_nonneg fun i _ => mul_nonneg (hw.1 _) (hs i)

theorem avg_void (hw : Paths.Mass w) (hs : ∀ i, 0 ≤ s i) (hz : avg w s = 0)
    (t : I → ℝ) (he : ∀ i, s i = 0 → t i = 0) : avg w t = 0 := by
  have hu := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun i _ => mul_nonneg (hw.1 i) (hs i))).mp hz
  apply sum_eq_zero
  intro i hi
  rcases mul_eq_zero.mp (hu i hi) with h|h
  · rw [h,zero_mul]
  rw [he i h,mul_zero]

theorem centered (hw : Paths.Mass w) (s t : I → ℝ) :
    avg w (fun i => -(s i - avg w s)*(t i - avg w t)) =
      avg w s*avg w t - avg w (fun i => s i*t i) := by
  have h (i : I) : -(s i - avg w s)*(t i - avg w t) =
      avg w s*t i+s i*avg w t-avg w s*avg w t-s i*t i := by ring
  simp only [h,avg_minus,avg_plus,avg_scale,avg_right,avg_const hw]
  ring

theorem drop (hw : Paths.Mass w) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) :
    max (avg w s*avg w t-avg w (fun i => s i*t i)) 0 ≤
      avg w (fun i => charge (s i) (avg w t)) - avg w (fun i => charge (avg w s) (t i)) := by
  rcases (avg_nn hw hs).eq_or_lt with hv|ha
  · rw [← hv,avg_void hw hs hv.symm (fun i => s i*t i) (fun i h => by rw [h,zero_mul]),
      avg_void hw hs hv.symm (fun i => charge (s i) (avg w t)) (by intro i h; simp [charge,h])]
    simp [charge,avg]
  rcases (avg_nn hw ht).eq_or_lt with hv|hb
  · rw [← hv,avg_void hw ht hv.symm (fun i => s i*t i) (fun i h => by rw [h,mul_zero]),
      avg_void hw ht hv.symm (fun i => charge (avg w s) (t i)) (by intro i h; simp [charge,h])]
    simp [charge,avg]
  rw [← centered hw]
  apply le_trans _ ((avg_mono hw fun i => local_diff (hs i) (ht i) ha hb).trans_eq ?_)
  · exact max_le (avg_mono hw fun _ => le_max_left _ _) (avg_nn hw fun _ => le_max_right _ _)
  simp only [avg_minus,avg_scale,avg_plus,avg_const hw]
  ring

end LogRank.Saddle
