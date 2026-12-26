module

public import RankCompetition.NR01.FluxMatrix
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! A sum-of-squares identity for the differential expression. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.NR01.Flux

def quadratic (H G t j A B C E Z α β x y : ℝ) :=
  H*(α^2+β^2)+G*(x^2+y^2)+Z+
    2*(α*(-j*x-t*y+A) + β*(t*x-j*y+B) + C*x+E*y)

set_option maxHeartbeats 1000000 in
theorem form_nonneg {H G t j A B C E Z : ℝ} (α β x y : ℝ)
    (hh : 0 < H) (hk : 0 < H*G-t^2-j^2)
    (hs : 0 ≤ (H*G-t^2-j^2)*Z-G*(A^2+B^2)-H*(C^2+E^2)+
      2*(A*(-j*C-t*E)+B*(t*C-j*E))) :
    0 ≤ quadratic H G t j A B C E Z α β x y := by
  let K := H*G-t^2-j^2
  let S := K*Z-G*(A^2+B^2)-H*(C^2+E^2)+2*(A*(-j*C-t*E)+B*(t*C-j*E))
  have hK : 0 < K := hk
  have hS : 0 ≤ S := hs
  have he : H*K*quadratic H G t j A B C E Z α β x y =
      K*((H*α-j*x-t*y+A)^2+(H*β+t*x-j*y+B)^2) +
      (K*x+H*C+j*A-t*B)^2 + (K*y+H*E+t*A+j*B)^2 + H*S := by
    unfold S K quadratic
    ring
  apply nonneg_of_mul_nonneg_right _ (mul_pos hh hK)
  rw [he]
  positivity

set_option maxHeartbeats 800000 in
theorem of_minors (u v r₁ r₂ α β : ℝ)
    (hder : (α-a0 u v)^2+(β-b0 u v)^2 ≤ (radius u v)^2)
    (hq : (u-r₁)^2+(v-r₂)^2 ≤ 1)
    (hl : 0 ≤ lam u v) (hh : 0 < h u v) (hk : 0 < det u v) (hs : 0 ≤ schur u v) :
    0 ≤ 18 * (r₁^2+r₂^2+1-((u-r₁)^2+(v-r₂)^2)) - u^2 +
      ef u v r₁ r₂ α β + jg u v r₁ r₂ α β := by
  have hg : 0 < g u v := by
    have h₀ : 0 < h u v*g u v := by unfold det at hk; nlinarith [sq_nonneg (g1 u v),sq_nonneg (g2 u v)]
    exact pos_of_mul_pos_right h₀ hh.le
  have h1 : 0 ≤ quadratic (h u v) (g u v) (g1 u v) (g2 u v)
      (a u v) (b u v) (c u v) (e u v) (zz u v) α β r₁ r₂ :=
    form_nonneg α β r₁ r₂ hh hk hs
  have h2 := mul_nonneg hl (sub_nonneg.mpr hder)
  have h3 := mul_nonneg hg.le (sub_nonneg.mpr hq)
  convert add_nonneg (add_nonneg h1 h2) h3 using 1
  unfold quadratic ef jg a b c e zz g h curl d
  ring

end RankCompetition.NR01.Flux
