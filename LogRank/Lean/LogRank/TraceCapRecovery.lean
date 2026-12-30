module

public import LogRank.TraceCapProject

/-! Read all original points exactly while bounding the output weight independently of k. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.TraceCap

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square
variable {X Z : Type} [Fintype Z] {j d D k G W : ℕ} {w : Z → ℕ} {a ε L ξ c : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

open DoubleMark (squeeze_empty)
open DoubleMark.Strong (tolerance tolerance_ge)
open LinearRecovery (scale_bounds band_damping)

theorem broad_band_bound (hW : G ≤ W) (hlo : Low w G f) (hd : d ≤ D) (hD : d+d ≤ D)
    (h : 2*k ≤ d) (hk : 1 ≤ k) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε) (he : 0 < ε)
    (hw : let g := damp Z d L *ᵥ f
          Watched w G z x (concat g g + a • g) k ε)
    (hξ : 0 < ξ)
    (hγ : (4^(2*k)*tolerance d ε)^255 ≤ ξ^128)
    (hv : v ∈ broad w (2*W) ((2*(k:ℝ)) • z) x) (hv' : en v ≤ 1)
    (hv'' : (D+1)*en (missed w W (2*k) v) ≤ ε^2) :
    |lowBand k (damp Z d ((2*(k:ℝ))*L) *ᵥ f) ⬝ᵥ truncate hd v|^4 ≤
      (2:ℝ)^(122*(2*k)) * ξ := by
  let c := (2*(k:ℝ))
  let g := lowBand k (damp Z d (c*L) *ᵥ f)
  obtain ⟨hc,hL',_⟩ := scale_bounds hk hl ht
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
  refine Fast.Sobolev.inverse (by omega) ((truncate_en _ h).trans hg)
    ((truncate_en _ _).trans hv1) hv₀ hg'
    (truncate_degree h (lowBand_degree k _)) (by omega) (he.trans_le hp)
    (squeeze_short h (F₀_short w W (c • z) x)) hr
    (squeeze_empty h w _ _ x) (band_damping h hk hf hl) ?_ hξ hγ
  intro s hs hsk H hh
  rw [show ((2*k:ℕ):ℝ) = c by unfold c; norm_num]
  exact TraceCap.watched_measure hW h hf hl ht ha hw hc s hs hsk H hh

/-- The watch remains on the original points at scale L. The scaled points
and the coefficients are both changed by the monitored length. -/
theorem recover (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
    (hW : G ≤ W) (hg : Low w G f)
    (hk : 1 ≤ k) (hkd : 2*k ≤ d) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (he : 0 < ε)
    (r : Z → ℝ) (hr : Scaled r w W (2*k) (d+d) ε)
    (a : ℝ) (ha : |a| ≤ ε)
    (hwatch : let p := damp Z d L *ᵥ f
              Watched w G z x (concat p p + a • p) k ε)
    (hξ : 0 < ξ) (hε : ε^4 ≤ ξ)
    (hγ : (4^(2*k)*tolerance d ε)^255 ≤ ξ^128) :
    let z' := (2*(k:ℝ)) • z
    ∃ g : Key Z (d+d) → ℝ,
      Low w (2*W) g ∧
      g (empty Z (d+d)) = 0 ∧
      (∀ i, Jet.eval (inflate r z' i-inflate r z' x) ⬝ᵥ g =
        Jet.eval (z' i-z' x) ⬝ᵥ (damp Z d ((2*(k:ℝ))*L) *ᵥ f)) ∧
      en g ^ 2 ≤ (2:ℝ)^(128*(2*k)) * ξ := by
  intro z'
  obtain ⟨_,hl',ht'⟩ := scale_bounds hk hl ht
  apply project w G z' x hW hg hk hf hz hl' ht' hξ hε r hr
  intro v hm hv hv'
  exact broad_band_bound hW hg (Nat.le_add_right d d) le_rfl hkd hk hf hz hl ht ha he
    hwatch hξ hγ hm hv hv'

/-- Evaluation against the original monitored coefficient vector. -/
theorem recover_base (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
    (hW : G ≤ W) (hg : Low w G f)
    (hk : 1 ≤ k) (hkd : 2*k ≤ d) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (he : 0 < ε)
    (r : Z → ℝ) (hr : Scaled r w W (2*k) (d+d) ε)
    (a : ℝ) (ha : |a| ≤ ε)
    (hwatch : let p := damp Z d L *ᵥ f
              Watched w G z x (concat p p + a • p) k ε)
    (hξ : 0 < ξ) (hε : ε^4 ≤ ξ)
    (hγ : (4^(2*k)*tolerance d ε)^255 ≤ ξ^128) :
    let z' := (2*(k:ℝ)) • z
    ∃ g : Key Z (d+d) → ℝ,
      Low w (2*W) g ∧
      g (empty Z (d+d)) = 0 ∧
      (∀ i, Jet.eval (inflate r z' i-inflate r z' x) ⬝ᵥ g =
        Jet.eval (z i-z x) ⬝ᵥ (damp Z d L *ᵥ f)) ∧
      en g ^ 2 ≤ (2:ℝ)^(128*(2*k)) * ξ := by
  intro z'
  obtain ⟨g,hlo,h₀,hval,hprice⟩ := recover w G z x hW hg hk hkd hf hz hl ht he
    r hr a ha hwatch hξ hε hγ
  refine ⟨g,hlo,h₀,?_,hprice⟩
  intro i
  refine (hval i).trans ?_
  let c := (2*(k:ℝ))
  have hc : 0 < c := zero_lt_one.trans_le (scale_bounds hk hl ht).1
  have heq : damp Z d (c*L) *ᵥ f = damp Z d c *ᵥ (damp Z d L *ᵥ f) := by
    funext b
    rw [damp_apply,damp_apply,damp_apply,mul_pow,mul_inv,mul_assoc]
  change Jet.eval (c • z i - c • z x) ⬝ᵥ (damp Z d (c*L) *ᵥ f) = _
  rw [heq,← smul_sub,dotProduct_mulVec,← mulVec_transpose,damp_symm,damp_eval hc.ne']

end LogRank.Grade.TraceCap
