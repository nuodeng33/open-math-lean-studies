module

public import LogRank.MarbleOffset

/-! One derivative order of the screen and the actual two-scale price. -/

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

theorem screen {R M μ U a : ℝ} {s : ℕ} (hs : s ≤ h)
    (hr : Cap R (pad J + t)) (hm : Cap M (5*pad J + 4*t))
    (hμ : Cap μ (pad J + phase J t)) (hu : 0 ≤ U)
    (ha : Cap a (9*pad J - 8*J)) :
    Cap (Fold.screenCost K d h s ρ ε δ R M μ U a) (21*pad J - 2*J + phase J t) := by
  have hc := x.coefficient.mul (x.offset hr hm hμ hu)
  have hd := ((x.small (by norm_num : (0:ℝ) ≤ 10) (by norm_num)).mul x.degree).mul x.del.sq
  have he := x.plus (18*pad J - 2*J + phase J t) hc hd
    (by linarith only) (by linarith only [x.floor,x.pad_pos,x.pos])
  have hp := ((x.power s hs).mul ha).mul x.bound_h
  have hq := x.plus (20*pad J - 2*J + phase J t) hp (x.two.mul he)
    (by linarith only [x.floor,x.pad_pos,x.pos]) (by linarith only)
  rw [Fold.screenCost]
  exact (x.two.mul hq).weak (by linarith only)

theorem pair {s : ℕ} (hs : s ≤ h) :
    Cap (AdjoinPlus.price K d h s ρ ε δ (Virga.amp 1 κ₀ t) (Virga.amp 2 κ₁ t)
      (b^2*8) (Mica.remainder h j ε b)) (22*pad J - 2*J + phase J t) := by
  have hr := (x.power h le_rfl).mul x.half
  have hm := (x.power h le_rfl).sq.mul (x.amp0.sq.sq.mul x.prior)
  have hμ := x.amp1.sq.mul (x.amp.sq.mul (x.small (by norm_num : (0:ℝ) ≤ 8)
    (by norm_num)))
  have hη := x.amp1.mul x.residual
  have he := x.defect hr (hη.weak (by linarith only [x.hi,x.pos]))
  have ho := x.screen hs hr (hm.weak (by linarith only))
    (hμ.weak (by linarith only [x.second]))
    (add_nonneg (x.half.sq.mul x.prior).nonneg hμ.nonneg) he
  rw [AdjoinPlus.price,Adjoin.pairPrice]
  exact ((x.power s hs).mul ho).weak (by linarith only)

end Window

end LogRank.Marble
