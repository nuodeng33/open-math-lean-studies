module

public import LogRank.RegularError

/-! A margin certificate may overshoot on either family of cells.
There is no uniform bound on its entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

variable {e t : ℝ} {S : X → Y → ℝ}

def Margin (f : X → Y → Bool) (b : Bool) (S : X → Y → ℝ) : Prop :=
  ∀ x y, (f x y = b → 1 ≤ S x y) ∧ (f x y ≠ b → S x y ≤ 0)

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem margin_yes (f : X → Y → Bool) (b : Bool) : Margin f b (yes f b) := by
  intro i j
  simp only [yes]
  split <;> simp_all

theorem Regular.kept (hr : Regular f b p q e t) (hp : Law p) (hq : Law q) :
    e/8 ≤ interaction (bad f b) p q := by
  have hm : expectation (yes f b) p q = 1 - expectation (bad f b) p q := by
    have he : yes f b = (fun _ _ => 1) - bad f b := by
      funext x y
      simp only [yes,Pi.sub_apply,SparsePhase.entry]
      split <;> norm_num
    rw [he,expect_sub,expect_const hp hq]
  have hh : 1/3 ≤ expectation (yes f b) p q := by
    rw [hm]
    linarith only [(abs_le.mp (hr.global hp)).2,hr.half,hr.high]
  have he : expectation ((3*e/8) • yes f b) p q ≤
      expectation (yes f b * residual (bad f b) p q) p q := by
    apply expectation_mono hp hq
    intro i j
    simp only [yes,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    split
    next h => simpa using (hr.signed hp i j).1 h
    simp
  rw [expect_mul,interaction_eq hp hq] at he
  have ht := hr.pos
  linarith only [he,mul_le_mul_of_nonneg_left hh ht.le]

theorem Regular.backed (hr : Regular f b p q e t) (hp : Law p) (hq : Law q)
    (hs : Margin f b S) :
    interaction (bad f b) p q ≤ expectation (S * residual (bad f b) p q) p q := by
  rw [← interaction_eq hp hq]
  apply expectation_mono hp hq
  intro i j
  simp only [Pi.mul_apply,yes]
  split
  next he =>
    exact mul_le_mul_of_nonneg_right ((hs _ _).1 he)
      ((show 0 ≤ 3*e/8 by have := hr.pos; positivity).trans ((hr.signed hp i j).1 he))
  next he =>
    exact mul_le_mul_of_nonpos_right ((hs i j).2 he)
      (((hr.signed hp i j).2 he).trans (by norm_num))

end LogRank.Signal
