module

public import LogRank.RillCap

/-! Pay for the constant of the short inverse separately from its precision. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.RillCap

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
variable {X Z : Type} [Fintype Z] {d D k G W : ℕ} {w : Z → ℕ} {a ε L ξ ζ c : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

open DoubleMark (squeeze_empty)
open DoubleMark.Strong (tolerance tolerance_ge)
open TraceCap (Scaled missed central_low low_left)

/-- Evaluation against the original monitored coefficient vector. -/
theorem recover_base {n : ℕ} (hi : Inverse n) (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
    (hW : G ≤ W) (hg : Low w G f)
    (hk : 1 ≤ k) (hkd : 2*k ≤ d) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hc : (2:ℝ)^6400 ≤ c) (hcN : 2^400*((n:ℝ)+1)^6 ≤ c)
    (hc' : ((2*k:ℕ):ℝ) ≤ c^(n+1))
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (he : 0 < ε)
    (r : Z → ℝ) (hr : Scaled r w W (2*k) (d+d) ε)
    (a : ℝ) (ha : |a| ≤ ε)
    (hwatch : let p := damp Z d L *ᵥ f
              Watched w G z x (concat p p + a • p) k ε)
    (hξ : 0 < ξ) (hε : ε^4 ≤ ξ)
    (hζ : 0 < ζ) (hγ : (4^(2*k)*tolerance d ε)^(2*n-1) ≤ ζ^n)
    (hpay : (2:ℝ)^(85*(2*k))*ζ ≤ ξ) :
    let z' := c • z
    ∃ g : Key Z (d+d) → ℝ,
      Low w (2*W) g ∧
      g (empty Z (d+d)) = 0 ∧
      (∀ i, Jet.eval (inflate r z' i-inflate r z' x) ⬝ᵥ g =
        Jet.eval (z i-z x) ⬝ᵥ (damp Z d L *ᵥ f)) ∧
      en g ^ 2 ≤ (2:ℝ)^(128*(2*k)) * ξ := by
  intro z'
  have hc₁ : 1 ≤ c := (one_le_pow₀ (by norm_num)).trans hc
  obtain ⟨hl',ht'⟩ := BasinCap.scale_bounds hk hc₁ hl ht
  obtain ⟨g,hlo,h₀,hval,hprice⟩ := TraceCap.project w G z' x hW hg hk hf hz hl' ht' hξ hε r hr
    (fun _ hm hv hv' => ((broad_band_bound hi hW hg (Nat.le_add_right d d) le_rfl hkd
      hk hf hz hc hcN hc' hl ht ha he hwatch hζ hγ hm hv hv').trans hpay).trans
      (le_mul_of_one_le_left hξ.le (one_le_pow₀ (by norm_num))))
  refine ⟨g,hlo,h₀,?_,hprice⟩
  intro i
  refine (hval i).trans ?_
  have hc₀ : 0 < c := zero_lt_one.trans_le hc₁
  have heq : damp Z d (c*L) *ᵥ f = damp Z d c *ᵥ (damp Z d L *ᵥ f) := by
    funext b
    rw [damp_apply,damp_apply,damp_apply,mul_pow,mul_inv,mul_assoc]
  change Jet.eval (c • z i - c • z x) ⬝ᵥ (damp Z d (c*L) *ᵥ f) = _
  rw [heq,← smul_sub,dotProduct_mulVec,← mulVec_transpose,damp_symm,damp_eval hc₀.ne']

end LogRank.Grade.RillCap
