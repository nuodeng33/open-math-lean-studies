module

public import LogRank.PrismSweepBase

/-! A common covariance frame tests both lists before either later contraction is supplied. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismSweep

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q r d p t : ℕ}

variable {H I J L Z Y : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {U V T : Finset Y}
    {A : Y → Matrix H I ℝ} {R : Y → Matrix H J ℝ}

def joined (A : Matrix H I ℝ) (R : Matrix H J ℝ) : Matrix H (I ⊕ J) ℝ :=
  (1/2:ℝ) • Matrix.fromCols A R

theorem joined_mass (A : Matrix H I ℝ) (R : Matrix H J ℝ) :
    Angle.mass (joined A R) = (1/2:ℝ)^2 * (Angle.mass A + Angle.mass R) := by
  rw [joined,adv_mass_smul]
  simp [Angle.mass_sum,Fintype.sum_sum_type,sum_add_distrib]

theorem joined_short {A : Matrix H I ℝ} {R : Matrix H J ℝ}
    (ha : Angle.mass A ≤ 1) (hr : Angle.mass R ≤ 1) :
    Angle.mass (joined A R) ≤ 1 := by
  rw [joined_mass]
  linarith only [ha,hr]

theorem joined_probe (Q : Matrix Z (H × L) ℝ) (A : Matrix H I ℝ) (R : Matrix H J ℝ)
    (w : L → ℝ) :
    probe Q (joined A R) w = (1/2:ℝ)^2 * (probe Q A w + probe Q R w) := by
  rw [probe_mass,probe_mass,probe_mass,joined,Matrix.mul_smul,Matrix.mul_fromCols,
    adv_mass_smul]
  simp [Angle.mass_sum,Fintype.sum_sum_type,sum_add_distrib]

theorem split_frame {C : Matrix H H ℝ} (h : ProbeFrame (fun i => joined (A i) (R i)) U C)
    {δ : ℝ} {w : L → ℝ} (hp : probe Q C w ≤ δ / 4) :
    avg U (fun i => probe Q (A i) w) ≤ δ ∧
    avg U (fun i => probe Q (R i) w) ≤ δ := by
  rw [h.measured Q w] at hp
  simp only [joined_probe,avg_mul,avg_add] at hp
  have hn {J : Type} [Fintype J] (G : Y → Matrix H J ℝ) :
      0 ≤ avg U (fun i => probe Q (G i) w) :=
    avg_nonneg fun i _ => by rw [probe_mass]; exact Angle.mass_nn _
  constructor
  · linarith only [hp,hn R]
  linarith only [hp,hn A]

end LogRank.PrismSweep
