module

public import LogRank.BasinRunCap
public import LogRank.RillInverse

/-! Recovery at a free input scale with a separate observation threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.RillCap

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
variable {X Z : Type} [Fintype Z] {d D k G W : ℕ} {w : Z → ℕ} {a ε L ξ c : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

open DoubleMark (squeeze_empty)
open DoubleMark.Strong (tolerance tolerance_ge)
open TraceCap (Scaled missed central_low low_left)

open BasinCap (scale_bounds band_damping)

theorem broad_band_bound {n : ℕ} (hi : Inverse n) (hW : G ≤ W) (hlo : Low w G f) (hd : d ≤ D) (hD : d+d ≤ D)
    (h : 2*k ≤ d) (hk : 1 ≤ k) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hc : (2:ℝ)^6400 ≤ c) (hcN : 2^400*((n:ℝ)+1)^6 ≤ c)
    (hc' : ((2*k:ℕ):ℝ) ≤ c^(n+1))
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε) (he : 0 < ε)
    (hw : let g := damp Z d L *ᵥ f
          Watched w G z x (concat g g + a • g) k ε)
    (hξ : 0 < ξ)
    (hγ : (4^(2*k)*tolerance d ε)^(2*n-1) ≤ ξ^n)
    (hv : v ∈ broad w (2*W) (c • z) x) (hv' : en v ≤ 1)
    (hv'' : (D+1)*en (missed w W (2*k) v) ≤ ε^2) :
    |lowBand k (damp Z d (c*L) *ᵥ f) ⬝ᵥ truncate hd v|^4 ≤
      (2:ℝ)^(85*(2*k)) * ξ := by
  let g := lowBand k (damp Z d (c*L) *ᵥ f)
  have hc₁ : 1 ≤ c := (one_le_pow₀ (by norm_num)).trans hc
  obtain ⟨hL',_⟩ := scale_bounds hk hc₁ hl ht
  have hL : 1 ≤ c*L := by
    have h₀ : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact (by linarith only [h₀] : (1:ℝ) ≤ 2*k).trans hL'
  have hg : en g ≤ 1 := (lowBand_cost _ _).trans ((damp_contractive Z d hL f).trans hf)
  have hg' : g (empty Z d) = 0 := (lowBand_empty _ _).trans ((damp_empty _ _).trans hz)
  have hk' : DegreeLE g (2*k) := fun u hu => lowBand_degree k _ u (by omega)
  have hv₀ := truncate_central (central_low hv) (h.trans hd)
  have hlow : Low w W g := by
    intro a ha'
    unfold g
    rw [lowBand,Pi.sub_apply,above,damp_apply,hlo a (by omega),mul_zero]
    split <;> simp
  have hv1 : en (low w W v) ≤ 1 := (low_short w W v).trans hv'
  have hp := tolerance_ge d he.le
  have hr := TraceCap.broad_close h hd hD (c • z) x hv
    (hv''.trans (pow_le_pow_left₀ he.le hp 2))
  rw [low_left hlow hd,← truncate_dot h hk']
  have hr' : truncate h (truncate hd (low w W v)) =
      truncate (h.trans hd) (low w W v) := rfl
  rw [hr']
  refine hi hc hcN hc' (by omega) ((truncate_en _ h).trans hg)
    ((truncate_en _ _).trans hv1) hv₀ hg'
    (truncate_degree h (lowBand_degree k _)) (by omega) (he.trans_le hp)
    (squeeze_short h (F₀_short w W (c • z) x)) hr
    (squeeze_empty h w _ _ x) (band_damping h hk hf hc₁ hl) ?_ hξ hγ
  intro s hs hsk H hh
  exact TraceCap.watched_measure hW h hf hl ht ha hw hc₁ s hs hsk H hh

end LogRank.Grade.RillCap
