module

public import LogRank.BrookRunCap

/-! Pay for the constant of the short inverse separately from its precision. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.BrookCap

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
variable {X Z : Type} [Fintype Z] {d D k G W : ℕ} {w : Z → ℕ} {a ε L ξ ζ c C : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

open DoubleMark (squeeze_empty)
open DoubleMark.Strong (tolerance tolerance_ge)
open TraceCap (Scaled missed central_low low_left)

/-- The observation scale stays fixed while the short inverse uses a separate scale. -/
theorem recover (hi : Inverse C) (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
    (hW : G ≤ W) (hg : Low w G f)
    (hk : 1 ≤ k) (hkd : 2*k ≤ d) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hc : 4 ≤ c) (hc' : C * ((2*k:ℕ):ℝ)^3 ≤ c^32)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (he : 0 < ε)
    (r : Z → ℝ) (hr : Scaled r w W (2*k) (d+d) ε)
    (a : ℝ) (ha : |a| ≤ ε)
    (hwatch : let p := damp Z d L *ᵥ f
              Watched w G z x (concat p p + a • p) k ε)
    (hξ : 0 < ξ) (hε : ε^4 ≤ ξ)
    (hζ : 0 < ζ) (hγ : (4^(2*k)*tolerance d ε)^255 ≤ ζ^128)
    (hpay : C^(2*k)*ζ ≤ ξ) :
    let z' := c • z
    ∃ g : Key Z (d+d) → ℝ,
      Low w (2*W) g ∧
      g (empty Z (d+d)) = 0 ∧
      (∀ i, Jet.eval (inflate r z' i-inflate r z' x) ⬝ᵥ g =
        Jet.eval (z' i-z' x) ⬝ᵥ (damp Z d (c*L) *ᵥ f)) ∧
      en g ^ 2 ≤ (2:ℝ)^(128*(2*k)) * ξ := by
  intro z'
  obtain ⟨hl',ht'⟩ := scale_bounds hk (by linarith only [hc] : 1 ≤ c) hl ht
  apply TraceCap.project w G z' x hW hg hk hf hz hl' ht' hξ hε r hr
  intro v hm hv hv'
  have hb := broad_band_bound hi hW hg (Nat.le_add_right d d) le_rfl hkd hk hf hz hc hc' hl ht ha he
    hwatch hζ hγ hm hv hv'
  exact (hb.trans hpay).trans (le_mul_of_one_le_left hξ.le (one_le_pow₀ (by norm_num)))

/-- Evaluation against the original monitored coefficient vector. -/
theorem recover_base (hi : Inverse C) (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
    (hW : G ≤ W) (hg : Low w G f)
    (hk : 1 ≤ k) (hkd : 2*k ≤ d) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hc : 4 ≤ c) (hc' : C * ((2*k:ℕ):ℝ)^3 ≤ c^32)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (he : 0 < ε)
    (r : Z → ℝ) (hr : Scaled r w W (2*k) (d+d) ε)
    (a : ℝ) (ha : |a| ≤ ε)
    (hwatch : let p := damp Z d L *ᵥ f
              Watched w G z x (concat p p + a • p) k ε)
    (hξ : 0 < ξ) (hε : ε^4 ≤ ξ)
    (hζ : 0 < ζ) (hγ : (4^(2*k)*tolerance d ε)^255 ≤ ζ^128)
    (hpay : C^(2*k)*ζ ≤ ξ) :
    let z' := c • z
    ∃ g : Key Z (d+d) → ℝ,
      Low w (2*W) g ∧
      g (empty Z (d+d)) = 0 ∧
      (∀ i, Jet.eval (inflate r z' i-inflate r z' x) ⬝ᵥ g =
        Jet.eval (z i-z x) ⬝ᵥ (damp Z d L *ᵥ f)) ∧
      en g ^ 2 ≤ (2:ℝ)^(128*(2*k)) * ξ := by
  intro z'
  obtain ⟨g,hlo,h₀,hval,hprice⟩ := recover hi w G z x hW hg hk hkd hf hz hc hc' hl ht he
    r hr a ha hwatch hξ hε hζ hγ hpay
  refine ⟨g,hlo,h₀,?_,hprice⟩
  intro i
  refine (hval i).trans ?_
  have hc₀ : 0 < c := by linarith only [hc]
  have heq : damp Z d (c*L) *ᵥ f = damp Z d c *ᵥ (damp Z d L *ᵥ f) := by
    funext b
    rw [damp_apply,damp_apply,damp_apply,mul_pow,mul_inv,mul_assoc]
  change Jet.eval (c • z i - c • z x) ⬝ᵥ (damp Z d (c*L) *ᵥ f) = _
  rw [heq,← smul_sub,dotProduct_mulVec,← mulVec_transpose,damp_symm,damp_eval hc₀.ne']

end LogRank.Grade.BrookCap
