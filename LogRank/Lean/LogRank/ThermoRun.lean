module

public import LogRank.ThermoCert
public import LogRank.ThermoRates

/-! Numerical and operator hypotheses shared by the heated and unheated fields. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
variable {M : Matrix I (I × I) ℝ} {w ρ κ g σ b : I → ℝ}
    {r ε a : ℝ} {Q : FieldOf I} {H : I → FieldOf I}

structure Run (M : Matrix I (I × I) ℝ) (w ρ κ g : I → ℝ)
    (d m : ℕ) (r ε : ℝ) : Prop where
  cert : Cert M w ρ κ
  pos : ∀ i, 0 < κ i
  one : ∀ i, κ i ≤ 1
  split : ∀ i, κ i ≤ ρ i
  load : ∀ i, ρ i ≤ 512 * g i
  deg : 1 ≤ d
  layers : d ≤ 2^m
  radius : 0 < r
  err : 0 < ε
  small : ε ≤ 1
  scale : 2^40 * ((m:ℝ)+2) * √(d:ℝ) ≤ ε * r

def Valid (σ : I → ℝ) : Prop :=
  ∀ i, 1/4 ≤ σ i ∧ σ i ≤ 2

theorem Run.rho (x : Run M w ρ κ g d m r ε) (i : I) : 0 ≤ ρ i :=
  (x.pos i).le.trans (x.split i)

theorem Run.nonneg (x : Run M w ρ κ g d m r ε) (i : I) : 0 ≤ g i := by
  linarith only [x.rho i,x.load i]

omit [Fintype I] in
theorem Valid.pos (hs : Valid σ) (i : I) : 0 < σ i := by
  linarith only [(hs i).1]

omit [Fintype I] in
theorem Valid.abs (hs : Valid σ) (i : I) : |σ i| ≤ 2 := by
  rw [abs_of_pos (hs.pos i)]
  exact (hs i).2

omit [Fintype I] in
theorem Valid.inv (hs : Valid σ) (i : I) : (σ i)⁻¹ ≤ 4 := by
  rw [inv_le_comm₀ (hs.pos i) (by norm_num),← one_div]
  exact (hs i).1

omit [Fintype I] in
theorem Valid.nozzle (hs : Valid σ) (hr : 0 < r) (i : I) :
    |Brook.nozzle r σ i| ≤ 4/r := by
  rw [Brook.nozzle,abs_of_pos (inv_pos.mpr (mul_pos hr (hs.pos i))),
    mul_inv,mul_comm,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hs.inv i) (inv_pos.mpr hr).le

end LogRank.Thermo
