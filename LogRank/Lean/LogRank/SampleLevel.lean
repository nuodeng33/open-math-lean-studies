module

public import LogRank.SampleSlices

/-! Uniform conditional mean bounds give exponential upper level estimates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

def Controlled (K : ℝ) (U : Finset Y) (g : Y → ℝ) : Prop :=
  ∀ V ⊆ U, V.Nonempty →
    K * avg V g ≤ 2 * (K * avg U g) + 2 * (1 + log ((U.card : ℝ) / V.card))

theorem Regular.controlled (h : Regular K w U) (hk : 0 < K)
    {D : Matrix J I ℝ} (hd : Contractive D) :
    Controlled K U (fun y => test D (w y)) := by
  intro V hs hv
  have hu := mul_le_mul_of_nonneg_left (h.2 D hd V hs hv) hk.le
  rw [mul_add,mul_div_cancel₀ _ hk.ne'] at hu
  linarith only [hu]

theorem Controlled.average {Z : Type} {W : Finset Z} {g : Y → Z → ℝ}
    (hw : W.Nonempty) (h : ∀ z, Controlled K U (fun y => g y z)) :
    Controlled K U (fun i => avg W (g i)) := by
  intro V hs hv
  have hu := avg_mono (U := W) (fun z _ => h z V hs hv)
  rw [avg_mul,avg_add,avg_mul,avg_mul,avg_const hw] at hu
  rw [avg_comm V W g,avg_comm U W g]
  exact hu

theorem avg_flag (U : Finset Y) (P : Y → Prop) [DecidablePred P] :
    avg U (fun y => if P y then (1:ℝ) else 0) =
      ((U.filter P).card : ℝ) / U.card := by
  rw [avg,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem Controlled.tail {g : Y → ℝ} (h : Controlled K U g) (hu : U.Nonempty)
    (s : ℝ) {z : ℝ} (hz : 2 * (K * avg U g) + 2 * (1+s) ≤ z) :
    avg U (fun y => if z < K * g y then (1:ℝ) else 0) ≤ exp (-s) := by
  let V := U.filter fun y => z < K * g y
  rw [avg_flag]
  change (V.card:ℝ) / U.card ≤ _
  by_cases hv : V.Nonempty
  · have he := h V (filter_subset _ _) hv
    have ht : z ≤ K * avg V g := by
      rw [← avg_mul,← avg_const hv z]
      exact avg_mono fun i hi => (mem_filter.mp hi).2.le
    have hl : s ≤ log ((U.card:ℝ) / V.card) := by linarith only [ht,hz,he]
    have hd : log ((V.card:ℝ) / U.card) ≤ -s := by
      rw [log_div (card_real hv).ne' (card_real hu).ne']
      rw [log_div (card_real hu).ne' (card_real hv).ne'] at hl
      linarith only [hl]
    exact (log_le_iff_le_exp (div_pos (card_real hv) (card_real hu))).mp hd
  rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero,zero_div]
  exact (exp_pos _).le

end LogRank.Moment
