module

public import LogRank.KelvinDial
public import LogRank.CelsiusStep
public import LogRank.BrookDriverBudget
public import LogRank.BrookBracketSlope

/-! Free heated trajectories and the only estimate required on the nonlinear part of the driver. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

theorem sigma_lower (hc : 0 ≤ c) (i : ℕ) (t : ℝ) : 1/2 ≤ sigma c i t :=
  (V_lower i t).trans (le_mul_of_one_le_right (V_pos _ _).le
    (one_le_exp (mul_nonneg hc (g_pos _ _).le)))

theorem sigma_upper (hc : 0 ≤ c) (hc' : c ≤ 1/100) (i : ℕ) (t : ℝ) :
    sigma c i t ≤ 2 := by
  have h := Real.add_one_le_exp (-(c*g i t))
  rw [exp_neg] at h
  have hw := mul_le_mul_of_nonneg_left (g_le i t) hc
  have hh : 1/2 ≤ (exp (c*g i t))⁻¹ := by linarith only [hw,h,hc']
  rw [le_inv_comm₀ (by norm_num) (exp_pos _)] at hh
  exact (mul_le_of_le_one_left (exp_pos _).le (V_le_one i t)).trans
    (by simpa using hh)

def warm (β : I → ℕ) (c t : ℝ) (F : FieldOf I) :=
  Celsius.heat c (fun i => g (β i) t) F

def drive (M : Matrix I (I × I) ℝ) (d : ℕ) (r T : ℝ) (β : I → ℕ)
    (c t : ℝ) (F : FieldOf I) :=
  driver M d r (fun i => W T (β i) t) (fun i => sigma c (β i) t)
    (fun i => b (β i) t) (fun i => rate c (β i) t) F

def Perturb (M : Matrix I (I × I) ℝ) (d : ℕ) (r T : ℝ) (β : I → ℕ) (c t ε : ℝ) :=
  let w := fun i => W T (β i) t
  let σ := fun i => sigma c (β i) t
  let b₀ := fun i => b (β i) t
  let g₀ := fun i => g (β i) t
  ∀ Q, Within d Q → |bracket d Q
      (fire M d w (nozzle r σ) σ (start (b₀/σ) Q) - countOp b₀ Q)| ≤
    ε * (sqMean d Q + load d g₀ Q)

def Free (M : Matrix I (I × I) ℝ) (d : ℕ) (r T : ℝ) (β : I → ℕ) (c : ℝ)
    (P : ℝ → FieldOf I) : Prop :=
  ∀ t, Tangent (fun s => warm β c s (P s)) (drive M d r T β c t (warm β c t (P t))) t

theorem within_warm (β : I → ℕ) (c t : ℝ) (hf : Within k F) :
    Within k (warm β c t F) :=
  Celsius.within_heat _ _ hf

end LogRank.Kelvin
