module

public import LogRank.ArcTerm
public import LogRank.ArcBridge
public import LogRank.ArcReadSlot

/-! Move the unmarked evaluation to the coarser level at fixed cost per original mark. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {G H J P : Op Z d} {B : Bi Z d}


variable {u : ℝ}

private theorem term_on (hG : Gᵀ=G) (gG : G*G=G) (hJ : Jᵀ=J)
    (gJ : J*J=J) (hg : G*J=G)
    (hh : h ≤ k) (hp : 1 ≤ h) (hk : k+k=d) (hn : 2*n ≤ k-h)
    (hr : 0 ≤ r) (hr' : (2:ℝ)^64*(d:ℝ)^3 ≤ r^2) (hu : 1 ≤ u) (hu' : u^2*h ≤ (d:ℝ))
    (hX : 0 ≤ X)
    (hx : ∀ m, 1 ≤ m → m ≤ k → ∀ b : ℝ, 1 ≤ b → b^2*m ≤ (d:ℝ) →
      ((d:ℝ)^2*r^4)^m * four d (strokes r (stem Z d * patch G J b)
        (bent (bridgeMix J)*G) f (k-m) m) ≤ 65536^m * X) :
    16^n * (((d:ℝ)^2*r^4)^h * four d ((theta r (k-h) n:ℂ) •
      taylorTerm r (stem Z d * patch G J u) (bent (bridgeMix J)*G)
        (bridgeStep G J) f (k-h) h n)) ≤ (2:ℝ)^(32*h)*X := by
  have hd : h+2*n ≤ d := by omega
  rw [show ∀ c : ℝ, ∀ y : Tape (Key Z d) h → (Option (Key Z d) → ℂ) → ℂ,
      four d ((c:ℂ) • y) = c^4 * four d y from fun c y => four_scale _ y c]
  exact term_budget hp hd (by omega) hr hr' hu hu' hX (four_nn _ _)
    (taylor_four _ _ _ _ _ (by omega : h+(k-h)=k) hk hn)
    (bridge_taylor r f k h n hu (gain_one hp hd) hG gG hJ gJ hg)
    (hx _ (by omega) (by omega) _ (gain_one hp hd) (gain_sq hp n d).le)

theorem transport (hG : Gᵀ=G) (gG : G*G=G) (hJ : Jᵀ=J)
    (gJ : J*J=J) (hg : G*J=G)
    (hf : DegreeLE f k) (hh : h ≤ k) (hp : 1 ≤ h) (hk : k+k=d)
    (hr : 0 < r) (hr' : (2:ℝ)^64*(d:ℝ)^3 ≤ r^2) (hu : 1 ≤ u) (hu' : u^2*h ≤ (d:ℝ))
    (hX : 0 ≤ X)
    (hx : ∀ m, 1 ≤ m → m ≤ k → ∀ b : ℝ, 1 ≤ b → b^2*m ≤ (d:ℝ) →
      ((d:ℝ)^2*r^4)^m * four d (strokes r (stem Z d * patch G J b)
        (bent (bridgeMix J)*G) f (k-m) m) ≤ 65536^m * X) :
    ((d:ℝ)^2*r^4)^h * four d (strokes r (stem Z d * patch G J u)
      (bent (bridgeMix G)*G) f (k-h) h) ≤ ((2:ℝ)^36)^h*X := by
  let H := bent (bridgeMix J)*G
  let Y := fun n => (theta r (k-h) n : ℂ) •
    taylorTerm r (stem Z d * patch G J u) H (bridgeStep G J) f (k-h) h n
  have ht : H + bridgeStep G J = bent (bridgeMix G)*G := by
    unfold H bridgeStep
    exact add_sub_cancel _ _
  have he := strokes_taylor r (read_stem_zero (patch G J u)) (read_bent_zero (bridgeMix J) G)
    (bridge_zero G J) hf (by omega : h+(k-h)=k)
  rw [show bent (bridgeMix G)*G = _ from ht.symm,he]
  have hd : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hb : 0 < ((d:ℝ)^2*r^4)^h := by positivity
  rw [mul_comm,← le_div_iff₀ hb]
  apply (four_tail Y (by positivity : 0 ≤ (2:ℝ)^(32*h)*X / ((d:ℝ)^2*r^4)^h) ?_).trans
  · rw [← mul_div_assoc,div_le_div_iff_of_pos_right hb,← mul_assoc,← pow_mul]
    have hw : 16*(2:ℝ)^(32*h) ≤ 2^(36*h) := by
      rw [show (16:ℝ)=2^4 by norm_num,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right hw hX
  intro n hn
  rw [le_div_iff₀ hb,mul_assoc,mul_comm (four d _)]
  exact term_on hG gG hJ gJ hg hh hp hk (by omega) hr.le hr' hu hu' hX hx

end LogRank.Square.Fast.Arc
