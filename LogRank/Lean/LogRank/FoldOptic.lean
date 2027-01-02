module

public import LogRank.FoldOpticFactor

/-! For actual moment probes the full squared residual is at most the squared
tail price times the cost of the right factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Matrix Jet Compression Grade Square Square.Fast
open Square.Fast.DoubleMark (boost boost_mass)
open scoped Classical

variable {X Z : Type} [Fintype Z] {h d n W : ℕ} {a : ℕ → ℝ} {c t ε : ℝ}
    {w : Z → ℕ} {z : X → Z → ℝ} {x : X}
    {v : Key Z n → ℝ} {H B : Op Z h}

private theorem project_error (p : h ≤ d) (w : Z → ℕ) (W : ℕ) (z : X → Z → ℝ) (x : X)
    (hc : 1 ≤ c) (h₀ : ∀ i, H (empty Z h) i = 0) :
    Angle.mass (boost c (expandProbe p (F₀ w W z x) H) -
      boost c (keyPad Z p * H * (keyPad Z p)ᵀ)) ≤
    Angle.mass ((1-F₀ (d := d) w W z x) * keyPad Z p * H) := by
  let A := expandProbe p (F₀ w W z x) H
  let L := keyPad Z p * H * (keyPad Z p)ᵀ
  have hz (i) : (A-L) (empty Z d) i = 0 := by
    have hz₁ : A (empty Z d) i = 0 := by
      unfold A expandProbe
      rw [Matrix.mul_assoc,Matrix.mul_assoc]
      exact (F₀_mem w W z x _).2
    have hz₂ : L (empty Z d) i = 0 := by
      unfold L
      rw [Matrix.mul_assoc,pad_empty]
      simp [Matrix.mul_apply,h₀]
    rw [Matrix.sub_apply,hz₁,hz₂,sub_zero]
  rw [← boost_sub]
  apply (boost_mass hc hz).trans
  have he : A-L = -((1-F₀ (d := d) w W z x) * keyPad Z p * H * (keyPad Z p)ᵀ) := by
    unfold A L expandProbe
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.sub_mul,neg_sub]
  rw [he,show ∀ M : Op Z d, Angle.mass (-M) = Angle.mass M from
    fun M => by simp only [Angle.mass_sum,Matrix.neg_apply,neg_sq]]
  exact adv_mass_right (keyPad_short Z p).trans _

theorem optic_residual (p : h ≤ d) (hd : d ≤ n) (hD : d+d ≤ n)
    (ha : ∀ i, 1 ≤ a i) (hc : 1 ≤ c)
    (hv : attenuate (a ∘ w) v ∈ broad w (2*W) z x)
    (ht : ((n:ℝ)+1)*en (TraceCap.missed w W h (attenuate (a ∘ w) v)) ≤ ε^2)
    (he : hankel (truncate (p.trans hd) (low w W (attenuate (a ∘ w) v))) * B = H)
    (hb : Cost B (t^2)) :
    Angle.mass (boost c (expandProbe p (F₀ w W z x) H) -
      (optic p (p.trans hd) W ha hc).act w v * opticRight p B) ≤ (t*ε)^2 := by
  have h₀ (i) : H (empty Z h) i = 0 := by
    rw [← he]
    simp [Matrix.mul_apply,hankel_empty]
  rw [optic_factor p (p.trans hd) ha hc he]
  apply (project_error p w W z x hc h₀).trans
  rw [← he,← Matrix.mul_assoc,mul_pow]
  exact (hb.right_mul (sq_nonneg _) _).trans (mul_le_mul_of_nonneg_left
    ((hankel_residual_mass p hd hD hv).trans ht) (sq_nonneg _))

theorem optic_scaled (p : h ≤ d) (hd : d ≤ n) (hD : d+d ≤ n)
    (ha : ∀ i, 1 ≤ a i) (hc : 1 ≤ c)
    (hr : TraceCap.Scaled (a ∘ w) w W h n ε)
    (hv : v ∈ broad w (2*W) (lens a w z) x) (hn : en v ≤ 1)
    (he : hankel (truncate (p.trans hd) (low w W (attenuate (a ∘ w) v))) * B = H)
    (hb : Cost B (t^2)) :
    Angle.mass (boost c (expandProbe p (F₀ w W z x) H) -
      (optic p (p.trans hd) W ha hc).act w v * opticRight p B) ≤ (t*ε)^2 :=
  optic_residual p hd hD ha hc (broad_attenuate hr.1 z x hv)
    (TraceCap.tail hr v hn) he hb

end LogRank.Fold
