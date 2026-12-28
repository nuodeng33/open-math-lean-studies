module

public import LogRank.HorizonMeasure
public import LogRank.HorizonWindow
public import LogRank.HorizonTail
public import LogRank.GradeRecoverSnap

/-! Pairing estimates with automatic high orders. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Horizon

open Grade
open Equiv Finset Matrix Jet Compression Square
open scoped Classical

variable {X Z : Type} [Fintype Z] {d D k G : ℕ} {w : Z → ℕ} {a ε L : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

theorem screen_band_bound (hrange : RangeOK w G) (hd : d ≤ D) (hD : d+d ≤ D)
    (h : 2*k ≤ d) (hk : 1 ≤ k) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε) (he : 0 < ε)
    (hw : let g := damp Z d L *ᵥ f
          Screen w G z x (concat g g + a • g) k L ε)
    (hv : v ∈ broad w (2*(2*k*G)) z x) (hv' : en v ≤ 1)
    (hv'' : (D+1)*en (above (2*k) v) ≤ ε^2) :
    |lowBand k (damp Z d L *ᵥ f) ⬝ᵥ truncate hd v|^4 ≤
      Fast.radix (2*k) ^ (60*(2*k)) * deepTolerance d ε := by
  let g := lowBand k (damp Z d L *ᵥ f)
  have hL : 1 ≤ L := by
    have h₀ : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [h₀,hl]
  have hg : en g ≤ 1 := (lowBand_cost _ _).trans ((damp_contractive Z d hL f).trans hf)
  have hg' : g (empty Z d) = 0 := (lowBand_empty _ _).trans ((damp_empty _ _).trans hz)
  have hk' : DegreeLE g (2*k) := fun w hw => lowBand_degree k _ w (by omega)
  have hc := broad_truncate hrange (h.trans hd) hv
  have hp := deepTolerance_ge d he.le
  have hr := broad_close hrange h hd hD z x hv
    (hv''.trans (pow_le_pow_left₀ he.le hp 2))
  rw [← truncate_dot h hk']
  have hr' : truncate h (truncate hd v) = truncate (h.trans hd) v := rfl
  rw [hr']
  refine alternative (by omega) ((truncate_en _ h).trans hg)
    ((truncate_en _ _).trans hv') hc hg'
    (truncate_degree h (lowBand_degree k _)) (by omega) (he.trans_le hp)
    (squeeze_short h (F₀_short w (2*k*G) z x)) hr ?_
  intro n hn hn'
  by_cases hneed : Need k L ε n
  · exact Or.inl (needed_measure h hf hl ht ha hw n hn hn' hneed)
  right
  intro H hH hem
  exact (automatic_read h hf hl hn hn' hneed H hH hem).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))

theorem screen_pair_bound (hrange : RangeOK w G) (hd : d ≤ D) (hD : d+d ≤ D)
    (h : 2*k ≤ d) (hk : 1 ≤ k) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hw : let g := damp Z d L *ᵥ f
          Screen w G z x (concat g g + a • g) k L ε)
    (hv : v ∈ broad w (2*(2*k*G)) z x) (hv' : en v ≤ 1)
    (hv'' : (D+1)*en (above (2*k) v) ≤ ε^2) :
    |(damp Z d L *ᵥ f) ⬝ᵥ truncate hd v|^4 ≤
      Fast.radix (2*k) ^ (64*(2*k)) * ((d:ℝ)+1) * ε := by
  let p := damp Z d L *ᵥ f
  let j := 60*(2*k)
  have hlo := screen_band_bound hrange hd hD h hk hf hz hl ht ha he hw hv hv' hv''
  have hhi : |above k p ⬝ᵥ truncate hd v|^4 ≤ ε := by
    have hg : (above k p ⬝ᵥ truncate hd v)^2 ≤ ε^2 :=
      (Angle.cs _ _).trans ((mul_le_of_le_one_right (en_nn _)
        ((truncate_en _ _).trans hv')).trans (damp_tail_one hf hk hl ht))
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
    exact (pow_le_pow_left₀ (sq_nonneg _) hg 2).trans
      (by rw [← pow_mul]; simpa using pow_le_pow_of_le_one he.le he' (by decide : 1 ≤ 2*2))
  have ha' := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (n := j) (Fast.radix_ge (2*k)))
    (by linarith [Nat.cast_nonneg (α := ℝ) d] : (1:ℝ) ≤ (d:ℝ)+1)
  change |p ⬝ᵥ truncate hd v|^4 ≤ _
  rw [← lowBand_plus k p,add_dotProduct]
  apply (fourth_split _ _).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hlo hhi) (by norm_num)).trans
  have hh : 72 ≤ Fast.radix (2*k) ^ (4*(2*k)) := by
    have hh := pow_le_pow_left₀ (by norm_num) (Fast.radix_four (show 1 ≤ 2*k by omega)) 4
    norm_num at hh
    exact (by linarith : 72 ≤ Fast.radix (2*k)^4).trans
      (pow_le_pow_right₀ (Fast.radix_ge _) (by omega))
  rw [show 64*(2*k) = 4*(2*k)+j by unfold j; omega,pow_add]
  unfold deepTolerance
  have ht' := mul_le_mul_of_nonneg_right hh
    (mul_nonneg (zero_le_one.trans ha') he.le)
  linarith only [ht',mul_le_mul_of_nonneg_right ha' he.le]

end LogRank.Horizon
