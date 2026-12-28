module

public import LogRank.TagMinimum

/-! Every strictly feasible instance is the restriction of a minimum-norm one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable {T : Finset ℕ} [Fintype X] [Fintype Z] {z : X → Z → ℝ} {x : X}
    {p : Key Z d → ℝ}

theorem CoversMin.strict (h : CoversMin T k d C) (hk : 1 ≤ k) (hd : 2*k ≤ d)
    (hx : z x = 0) (ha : 0 < θ) (ho : θ ≤ ε) (he : ε ≤ 1)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε)
    (hr : 1 ≤ R) (hs : ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2)
    (hp : DegreeLE p k) (hz : p (empty Z d) = 0) (hn : en p < 1)
    (hv : ∀ i, Jet.eval (L⁻¹ • z i) ⬝ᵥ p ∈ ({0,θ} : Set ℝ))
    (hw : ∀ l ∈ T, ∀ H : Op Z d, Moment.Contractive H →
      (∀ i, H.col i ∈ positive z x) →
      en (Square.read H (residue L θ p) l) < ε^2*(1+Angle.mass H)) :
    ∃ g : Key Z (d+d) → ℝ, (∀ i, Jet.eval (R • z i) ⬝ᵥ g =
      Jet.eval (L⁻¹ • z i) ⬝ᵥ p) ∧ en g^2 ≤ C*ε := by
  obtain ⟨J,hJ,⟨M⟩⟩ := markers hk ha p
  have hL : L ≠ 0 := ((show 0 < 2*(k:ℝ) by positivity).trans_le hl).ne'
  obtain ⟨t,v,ht',hv',hen,hmin,hfit,hmon⟩ := promote M (by omega) (by omega) hL hx hp hn hw
  have hzero : v (empty _ _) = 0 := by
    have h₀ := original M hfit x
    simpa only [anchor M hx,hx,smul_zero,eval_zero,one_dot,hz] using h₀
  have hwatch : Observed T (tagged M z L t) (.inl x) (residue L θ v) ε :=
    fun l hmem H hc hcol => (hmon l hmem H hc hcol).le
  obtain ⟨g,hg,hbound⟩ := h _ _ v θ L R ε (anchor M hx) ha ho he hl ht hr hs hv'
    hzero hen hmin (allowed M hL ht'.ne' (by omega) hv hfit) hwatch
  refine ⟨down g,fun i => ?_,(pow_le_pow_left₀ (en_nn _) (down_en g) 2).trans hbound⟩
  rw [eval_down,← old_scaled M z i R L t,hg,original M hfit]

end LogRank.NilTest
