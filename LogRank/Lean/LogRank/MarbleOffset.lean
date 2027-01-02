module

public import LogRank.MarbleFactors

/-! Use the physical arm of the screen, keeping its independent error terms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Marble

open Real Finset Square.Fast.Brook
open scoped Classical
variable {K d h j N : ℕ} {J ρ ε δ b κ₀ κ₁ T t u : ℝ}

namespace Window

variable (x : Window K d h j N J ρ ε δ b κ₀ κ₁ t)
include x

theorem plus {A B u v : ℝ} (a : ℝ) (ha : Cap A u) (hb : Cap B v)
    (hl : u ≤ a-pad J) (hr : v ≤ a-pad J) : Cap (A+B) a :=
  (ha.add hb hl hr x.big).weak (by linarith only)

theorem two : Cap 2 (pad J) := x.small (by norm_num) (by norm_num)

theorem offset {R M μ U : ℝ}
    (hr : Cap R (pad J + t)) (hm : Cap M (5*pad J + 4*t))
    (hμ : Cap μ (pad J + phase J t)) (hu : 0 ≤ U) :
    Cap (Fold.offsetArm K h ρ ε R M μ U) (11*pad J + phase J t) := by
  have ha := x.regularizer.mul (x.optic.sq.mul hm)
  have hb := x.plus (3*pad J + phase J t) hμ (hr.mul x.eps).sq
    (by linarith only [x.pad_pos])
    (by linarith only [x.hi,x.floor,x.pos])
  have hc := (x.optic.mul hr).sq.mul (x.two.mul x.err)
  have hs := x.plus (8*pad J + phase J t) (x.two.mul hb) hc
    (by linarith only [x.pad_pos]) (by linarith only [x.first])
  have ht := x.plus (11*pad J + phase J t) ha (x.two.mul hs)
    (by linarith only [x.second]) (by linarith only [x.pad_pos])
  rw [Fold.offsetArm]
  exact ht.cut (le_min (by positivity) ht.nonneg) (min_le_right _ _)

theorem defect {R η : ℝ} (hr : Cap R (pad J + t)) (he : Cap η (4*pad J - 4*J)) :
    Cap (ε^2 * R^2 + η^2) (9*pad J - 8*J) :=
  x.plus _ (x.eps.sq.mul hr.sq) he.sq
    (by linarith only [x.hi,x.pad_pos,x.pos]) (by linarith only)

end Window

end LogRank.Marble
