module

public import LogRank.VirgaFrame

/-! A quadratic first mask and a linear second mask cover the full observation, including the last frequency. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Virga

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u g : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j}

variable {U V : Op Z h} {J : Type} [Fintype J] {C : Matrix (Key Z h) J ℝ}

theorem primary (A : Matrix (Key Z h) I ℝ) (hk : 0 < κ₀)
    (ht : t ≤ bandTime (N+1)) (i : Key Z h) :
    W (bandTime (N+1)) (AxisFlow.clock A 1 κ₀ N i) t ^ 2 ≤
      25 * (AxisFlow.j A 1 κ₀ t i)^2 + Iris.tail N t / 2 := by
  rw [Iris.tail,show ∀ x : ℝ, 8*x/2 = 4*x from fun x => by ring]
  by_cases hi : AxisFlow.clock A 1 κ₀ N i ≤ N
  · have he := AxisFlow.m_first A hk ht i
    rw [AxisFlow.m,ite_eq_left hi] at he
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_left₀ (W_pos _ _ _).le he 2).trans_eq (by ring)
  have he : AxisFlow.clock A 1 κ₀ N i = N+1 :=
    le_antisymm (AxisFlow.clock_bound _ _ _ _ _) (by omega)
  rw [he]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine (pow_le_pow_left₀ (W_pos _ _ _).le (AxisFlow.terminal_le N t) 2).trans_eq ?_
  rw [mul_pow,← exp_natCast_mul]
  norm_num
  ring_nf

theorem first_axes (hf : Shrink A (AxisFlow.ridge 1 κ₀ t) U) :
    U*Uᵀ = Iris.axes (AxisFlow.axes A) (fun i => (AxisFlow.j A 1 κ₀ t i)^2) := by
  rw [← Iris.cov_axes,hf.symmetric,AxisFlow.shrink_diagonal hf]
  rw [Matrix.mul_assoc _ (AxisFlow.axes A)ᵀ,← Matrix.mul_assoc (AxisFlow.axes A)ᵀ,
    ← Matrix.mul_assoc (AxisFlow.axes A)ᵀ,AxisFlow.axes_right_of,Matrix.one_mul,
    Iris.cov,transpose_mul,diagonal_transpose]

theorem masks (hf : Shrink A (AxisFlow.ridge 1 κ₀ t) U)
    (hv : Shrink C (AxisFlow.ridge 2 κ₁ t) V) (h₀ : 0 < κ₀) (h₁ : 0 < κ₁)
    (ht : t ≤ bandTime (N+1)) :
    let l := schedule A C κ₀ κ₁ N
    ((25:ℝ) • (U*Uᵀ+V) + Iris.tail N t • (1 : Op Z h) -
      axisCov (AxisFlow.axes A) (AxisFlow.axes C) (weights N l t)).PosSemidef := by
  intro l
  have he : V = Iris.axes (AxisFlow.axes C) (AxisFlow.j C 2 κ₁ t) :=
    AxisFlow.shrink_diagonal hv
  rw [first_axes hf,he,← axes_both]
  apply axisCov_le (AxisFlow.axes_left_of _) (AxisFlow.axes_left_of _)
  rintro (i|i)
  · exact primary A h₀ ht i
  exact (clock_covered A C h₀ h₁ ht le_rfl (.inr i)).trans
    (add_le_add (mul_le_mul_of_nonneg_right (by norm_num : (5:ℝ) ≤ 25)
      (AxisFlow.j_nonneg _ _ _ _ _)) le_rfl)

end LogRank.Virga
