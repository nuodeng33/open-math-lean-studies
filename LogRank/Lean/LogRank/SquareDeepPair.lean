module

public import LogRank.SquareDeepWindow

/-! Recover the pairing against the entire untruncated coefficient list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression
open scoped Classical

variable {X Z : Type} [Fintype Z] {d D k : ℕ} {a ε L : ℝ}
    {z : X → Z → ℝ} {x : X} {f : Key Z d → ℝ} {v : Key Z D → ℝ}

theorem deep_band_bound (hd : d ≤ D) (hD : d+d ≤ D)
    (h : 2*k ≤ d) (hk : 1 ≤ k) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε) (he : 0 < ε)
    (hw : let g := damp Z d L *ᵥ f
          Monitored z x (concat g g + a • g) k ε)
    (hv : v ∈ space z x) (hv' : en v ≤ 1)
    (hv'' : (D+1)*en (above (2*k) v) ≤ ε^2) :
    |lowBand k (damp Z d L *ᵥ f) ⬝ᵥ truncate hd v|^4 ≤
      2^(10*(2*k)^3+30*(2*k)^2+10*(2*k)+27) * deepTolerance d ε := by
  let g := lowBand k (damp Z d L *ᵥ f)
  have hL : 1 ≤ L := by
    have h₀ : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [h₀,hl]
  have hg : en g ≤ 1 := (lowBand_cost _ _).trans ((damp_contractive Z d hL f).trans hf)
  have hg' : g (empty Z d) = 0 := (lowBand_empty _ _).trans ((damp_empty _ _).trans hz)
  have hk' : DegreeLE g (2*k) := fun w hw => lowBand_degree k _ w (by omega)
  have hc : central v := by
    apply central_of_span
    apply Submodule.span_mono _ hv
    rintro _ ⟨i,rfl⟩
    exact ⟨z i-z x,rfl⟩
  have hp := deepTolerance_ge d he.le
  have hr := squeeze_close h hd hD z x hv
    (hv''.trans (pow_le_pow_left₀ he.le hp 2))
  rw [← truncate_dot h hk']
  have hr' : truncate h (truncate hd v) = truncate (h.trans hd) v := rfl
  rw [hr']
  exact deep_inversion (by omega) ((truncate_en _ h).trans hg)
    ((truncate_en _ _).trans hv') (truncate_central hc _) hg'
    (truncate_degree h (lowBand_degree k _)) le_rfl (he.trans_le hp)
    (squeeze_short h (F_contractive z x)) hr (deep_measure h hk hf hl ht ha hw)

theorem fourth_split (a b : ℝ) : |a+b|^4 ≤ 8*(|a|^4 + |b|^4) := by
  have h₁ : (a+b)^2 ≤ 2*(a^2+b^2) := by linarith only [sq_nonneg (a-b)]
  have h₂ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
  simp only [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
  linarith only [h₂,sq_nonneg (a^2-b^2)]

theorem deep_pair_bound (hd : d ≤ D) (hD : d+d ≤ D)
    (h : 2*k ≤ d) (hk : 1 ≤ k) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hw : let g := damp Z d L *ᵥ f
          Monitored z x (concat g g + a • g) k ε)
    (hv : v ∈ space z x) (hv' : en v ≤ 1)
    (hv'' : (D+1)*en (above (2*k) v) ≤ ε^2) :
    |(damp Z d L *ᵥ f) ⬝ᵥ truncate hd v|^4 ≤
      2^(10*(2*k)^3+30*(2*k)^2+10*(2*k)+40) * ((d:ℝ)+1) * ε := by
  let p := damp Z d L *ᵥ f
  let j := 10*(2*k)^3+30*(2*k)^2+10*(2*k)+27
  have hlo := deep_band_bound hd hD h hk hf hz hl ht ha he hw hv hv' hv''
  have hhi : |above k p ⬝ᵥ truncate hd v|^4 ≤ ε := by
    have hg : (above k p ⬝ᵥ truncate hd v)^2 ≤ ε^2 :=
      (Angle.cs _ _).trans ((mul_le_of_le_one_right (en_nn _)
        ((truncate_en _ _).trans hv')).trans (damp_tail_one hf hk hl ht))
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
    exact (pow_le_pow_left₀ (sq_nonneg _) hg 2).trans
      (by rw [← pow_mul]; simpa using pow_le_pow_of_le_one he.le he' (by decide : 1 ≤ 2*2))
  have ha' := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (n := j) (show (1:ℝ) ≤ 2 by norm_num))
    (by linarith [Nat.cast_nonneg (α := ℝ) d] : (1:ℝ) ≤ (d:ℝ)+1)
  change |p ⬝ᵥ truncate hd v|^4 ≤ _
  rw [← lowBand_plus k p,add_dotProduct]
  apply (fourth_split _ _).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hlo hhi) (by norm_num)).trans
  change 8*(2^j * deepTolerance d ε+ε) ≤ 2^(j+13)*((d:ℝ)+1)*ε
  unfold deepTolerance
  rw [pow_add (2:ℝ) j 13]
  linarith only [mul_le_mul_of_nonneg_right ha' he.le,he]

end LogRank.Square
