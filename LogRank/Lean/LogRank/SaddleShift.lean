module

public import LogRank.CurveSupremum

/-! The same scalar function works for every finite coupled
splitting of both centers. Its full range grows at most like
the square of the dimension's bit length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Polynomial
variable {n d k r : ℕ} {a b M : ℝ} {P : ℝ[X]}

variable {g : Curve r} {p q : Vec r} {L : Set (Vec r)} {σ : ℝ}

variable {I : Type} [Fintype I] {w : I → ℝ} {G : I → Curve r}

variable {P Q : I → Vec r}

variable {R : I → ℝ} {b₀ : ℝ}

theorem mean_ok (hw : Paths.Mass w) (ha : ∀ i, Accept L (P i) (G i)) :
    Accept L (center w P) (blend w G) := by
  constructor
  · rw [blend_coeff]
    exact congrArg (center w) (funext fun i => (ha i).1)
  intro a ht q hq
  have hc : atTime (blend w G) a = center w (fun i => atTime (G i) a) := by
    ext j
    simp only [atTime,blend,center,avg,eval_finsetSum,eval_mul,eval_C]
  rw [hc,dot_center]
  exact abs_avg_le hw fun i => (ha i).2 a ht q hq

theorem no_loss (hw : Paths.Mass w) (hp : ∀ i, Good L (P i))
    (hq : ∀ i, unit (Q i)) (hl : ∀ i, Q i ∈ L) (hs : |σ| ≤ 1) :
    avg w (fun i => potential L σ (P i) (center w Q)) ≤
      avg w (fun i => potential L σ (center w P) (Q i)) := by
  apply upper hw hp
  intro G ha
  apply le_trans _ (avg_mono hw fun i => le_potential hs (hq i) (hl i) (mean_ok hw ha))
  have h₁ : avg w (fun i => value σ (center w Q) (G i)) =
      σ * dot (coord (blend w G) 1) (center w Q) - rate r * avg w (fun i => energy (G i)) := by
    rw [blend_coeff,dot_center]
    unfold value avg
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h₂ : avg w (fun i => value σ (Q i) (blend w G)) =
      σ * dot (coord (blend w G) 1) (center w Q) - rate r * energy (blend w G) := by
    rw [dot_center_right]
    unfold value
    rw [avg_sub hw]
    unfold avg
    rw [mul_sum]
    simp only [mul_left_comm σ]
  rw [h₁,h₂]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (mean_energy hw G) (rate_nn _)) _

def U (L : Set (Vec r)) (p q : Vec r) :=
  12*scale r-potential L 1 p q-potential L (-1) p q

theorem range_U (hp : Good L p) (hq : unit q) (hl : q ∈ L) :
    U L p q ∈ Set.Icc 0 (16*scale r) := by
  have h₁ := interval (by norm_num : |(1:ℝ)| ≤ 1) hp hq hl
  have h₂ := interval (by norm_num : |(-1:ℝ)| ≤ 1) hp hq hl
  unfold U
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem mean_U (hw : Paths.Mass w) (L : Set (Vec r)) (P Q : I → Vec r) :
    avg w (fun i => U L (P i) (Q i)) =
      12*scale r - avg w (fun i => potential L 1 (P i) (Q i)) -
      avg w (fun i => potential L (-1) (P i) (Q i)) := by
  unfold avg U
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hw.2,one_mul]

theorem shift_bound (hw : Paths.Mass w) (hp : ∀ i, Good L (P i))
    (hq : ∀ i, unit (Q i)) (hl : ∀ i, Q i ∈ L) :
    |gain w P Q| ≤ avg w (fun i => U L (P i) (center w Q)) -
      avg w (fun i => U L (center w P) (Q i)) := by
  rw [mean_U hw L P (fun _ => center w Q),mean_U hw L (fun _ => center w P) Q]
  have h₁ := reward hw hp hq hl (by norm_num : |(1:ℝ)| ≤ 1)
  have h₂ := reward hw hp hq hl (by norm_num : |(-1:ℝ)| ≤ 1)
  have h₃ := no_loss hw hp hq hl (by norm_num : |(1:ℝ)| ≤ 1)
  have h₄ := no_loss hw hp hq hl (by norm_num : |(-1:ℝ)| ≤ 1)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end LogRank.Saddle
