module

public import LogRank.HalveFlowColumns

/-! Normalize selected singular vectors and record their common quadratic mean. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.HalveFlow

open Finset Matrix Real Angle Moment
open scoped Classical

open StatePick

variable {H L : Type} [Fintype H] [Fintype L] {A : Matrix H L ℝ} {K m : ℕ}

structure Pick (K : ℕ) (A : Matrix H L ℝ) (m : ℕ) where
  W : View (Aᵀ * A)
  u : L
  e : Fin m ↪ L
  hp : 0 < W.d u
  pos : 0 < m
  max : ∀ i, W.d i ≤ W.d u
  low : ∀ i, W.d u ≤ 4 * W.d (e i)
  heavy : ∀ i, pot K A ≤ (K:ℝ) * m * W.d (e i) ^ K

namespace Pick
variable (S : Pick K A m)

def val (i : Fin m) : ℝ := S.W.d (S.e i)

def rho : ℝ := √((∑ i, S.val i) / (m:ℝ))

theorem vpos (i : Fin m) : 0 < S.val i := by
  unfold val
  linarith only [S.hp,S.low i]

include S in
theorem mp : 0 < (m:ℝ) := by exact_mod_cast S.pos

theorem vsum : 0 < ∑ i, S.val i := by
  let : Nonempty (Fin m) := ⟨⟨0,S.pos⟩⟩
  exact sum_pos (s := univ) (fun i _ => S.vpos i) univ_nonempty

theorem rp : 0 < S.rho := sqrt_pos.mpr (div_pos S.vsum S.mp)

theorem sum_val : ∑ i, S.val i = (m:ℝ) * S.rho^2 := by
  rw [rho,sq_sqrt (div_pos S.vsum S.mp).le,mul_div_cancel₀ _ S.mp.ne']

theorem lower : S.W.d S.u ≤ 4 * S.rho ^ 2 := by
  apply le_of_mul_le_mul_left _ S.mp
  calc
    _ = ∑ _i : Fin m, S.W.d S.u := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ ∑ i, 4 * S.val i := sum_le_sum fun i _ => S.low i
    _ = _ := by rw [← Finset.mul_sum,S.sum_val]; ring

theorem vmax (i : Fin m) : S.val i ≤ 4 * S.rho ^ 2 :=
  (S.max (S.e i)).trans S.lower

theorem cmp : √(S.W.d S.u) ≤ 2 * S.rho := by
  have := S.rp
  exact sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [S.lower]⟩

def leftFactor (i : Fin m) := (√(m:ℝ) * √(S.val i))⁻¹

def rightFactor (i : Fin m) := √(S.val i) / (√(m:ℝ) * S.rho)

theorem left_sq (i : Fin m) : S.leftFactor i ^ 2 = ((m:ℝ) * S.val i)⁻¹ := by
  rw [leftFactor,inv_pow,mul_pow,sq_sqrt S.mp.le,sq_sqrt (S.vpos i).le]

theorem right_sq (i : Fin m) :
    S.rightFactor i ^ 2 = S.val i / ((m:ℝ) * S.rho^2) := by
  rw [rightFactor,div_pow,sq_sqrt (S.vpos i).le,mul_pow,sq_sqrt S.mp.le]

theorem right_cap (i : Fin m) : S.rightFactor i ^ 2 ≤ 4 / (m:ℝ) := by
  rw [S.right_sq,div_le_div_iff₀ (mul_pos S.mp (sq_pos_of_pos S.rp)) S.mp]
  nlinarith only [mul_le_mul_of_nonneg_left (S.vmax i) S.mp.le]

theorem factor_eq (i : Fin m) :
    S.leftFactor i * S.val i = S.rho * S.rightFactor i := by
  have := S.rp
  have := S.mp
  have := S.vpos i
  rw [leftFactor,rightFactor]
  field_simp
  nlinarith only [sq_sqrt (S.vpos i).le]

end Pick

end LogRank.HalveFlow
