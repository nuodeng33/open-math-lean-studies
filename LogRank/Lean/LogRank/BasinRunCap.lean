module

public import LogRank.BasinRunInverse

/-! Recovery at a free input scale with a separate observation threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.BasinCap

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
variable {X Z : Type} [Fintype Z] {d D k G W : ℕ} {w : Z → ℕ} {a ε L ξ c : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

open DoubleMark (squeeze_empty)
open DoubleMark.Strong (tolerance tolerance_ge)
open TraceCap (Scaled missed central_low low_left)

theorem scale_bounds (hk : 1 ≤ k) (hc : 1 ≤ c) (hl : 2*(k:ℝ) ≤ L)
    (ht : (2*(k:ℝ)/L)^k ≤ ε) :
    2*(k:ℝ) ≤ c*L ∧ (2*(k:ℝ)/(c*L))^k ≤ ε := by
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hle := le_mul_of_one_le_left hL.le hc
  exact ⟨hl.trans hle,(pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by positivity) hL hle) k).trans ht⟩

theorem band_damping (h : 2*k ≤ d) (hk : 1 ≤ k) (hf : en f ≤ 1)
    (hc : 1 ≤ c) (hl : 2*(k:ℝ) ≤ L) :
    let p := damp Z d (c*L) *ᵥ f
    en (dilate (((2*k:ℕ):ℝ)*c) (truncate h (lowBand k p))) ≤ 1 := by
  intro p
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have hh : ((2*k:ℕ):ℝ)*c ≤ c*L := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm _ c]
    exact mul_le_mul_of_nonneg_left hl hc'.le
  exact (truncate_en (dilate (((2*k:ℕ):ℝ)*c) (lowBand k p)) h).trans
    ((lowBand_grade _ _ _).trans (damp_grade hf (by positivity) hh (by positivity)))

theorem broad_band_bound (hi : Inverse) (hW : G ≤ W) (hlo : Low w G f) (hd : d ≤ D) (hD : d+d ≤ D)
    (h : 2*k ≤ d) (hk : 1 ≤ k) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hc : (2:ℝ)^6400 ≤ c) (hc' : ((2*k:ℕ):ℝ) ≤ c^2048)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε) (he : 0 < ε)
    (hw : let g := damp Z d L *ᵥ f
          Watched w G z x (concat g g + a • g) k ε)
    (hξ : 0 < ξ)
    (hγ : (4^(2*k)*tolerance d ε)^255 ≤ ξ^128)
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
  refine hi hc hc' (by omega) ((truncate_en _ h).trans hg)
    ((truncate_en _ _).trans hv1) hv₀ hg'
    (truncate_degree h (lowBand_degree k _)) (by omega) (he.trans_le hp)
    (squeeze_short h (F₀_short w W (c • z) x)) hr
    (squeeze_empty h w _ _ x) (band_damping h hk hf hc₁ hl) ?_ hξ hγ
  intro s hs hsk H hh
  exact TraceCap.watched_measure hW h hf hl ht ha hw hc₁ s hs hsk H hh

end LogRank.Grade.BasinCap
