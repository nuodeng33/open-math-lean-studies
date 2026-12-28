module

public import LogRank.HorizonTail
public import LogRank.SquareDeep

/-! Even measurements are needed only while damping alone fails to pay
for the corresponding order of the unprojected finite window. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Horizon

open Equiv Finset Matrix Jet Square Compression
open scoped Classical

variable {X Z : Type} [Fintype Z] {d D k : ℕ} {f : Key Z d → ℝ}
    {a ε L : ℝ} {z : X → Z → ℝ} {x : X}

private theorem even_measure (h : 2*k ≤ d) (hk : 1 ≤ k) (hf : en f ≤ 1)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε)
    (hw : let g := damp Z d L *ᵥ f
          EvenTest z x (concat g g + a • g) k L ε)
    (s : ℕ) (hs : 1 ≤ s) (hsk : s ≤ k) (hneed : Need k L ε (s+s))
    (H : Op Z (2*k)) (hh : Moment.Contractive H) :
    let g := lowBand k (damp Z d L *ᵥ f)
    en (read (squeeze h (F z x) * H)
      (concat (truncate h g) (truncate h g)) (s+s)) ≤
      (deepTolerance d ε)^2*(1+Angle.mass H) := by
  intro g
  let p := damp Z d L *ᵥ f
  let q := concat p p + a • p
  let W := expandProbe h (F z x) H
  have hu : Moment.Contractive W := expandProbe_short h (F_contractive z x) hh
  have hm : en (read W q (s+s)) ≤ ε^2*(1+Angle.mass H) :=
    (hw s hs hsk hneed W hu (expandProbe_pos h z x H)).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (expandProbe_mass h (F_contractive z x) H)) (sq_nonneg _))
  have hs' : ((s+s:ℕ):ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show s+s ≤ 2*k by omega)
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hd : en (dilate ((s+s:ℕ):ℝ) p) ≤ 1 :=
    damp_grade hf (by positivity) (hs'.trans hl) hL
  have he : en (read W q (s+s) - read W (concat g g) (s+s)) ≤ 10*((d:ℝ)+1)*ε^2 :=
    (deep_read_error hu _ _ _).trans
      (grade_residual hd (damp_tail hf (by positivity) hs' hl hL ht) ha)
  rw [← truncate_concat]
  apply (squeeze_read h (F z x) H (lowBand_square k p) (s+s)).trans
  have hb := (en_diff (read W q (s+s))
    (read W q (s+s)-read W (concat g g) (s+s))).trans
    (mul_le_mul_of_nonneg_left (add_le_add hm he) (by norm_num))
  rw [sub_sub_cancel] at hb
  exact hb.trans (deep_budget d ε (Angle.mass_nn H))

private theorem even_inversion {v : Key Z d → ℝ} {P : Op Z d}
    (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : 2*k ≤ d)
    (he : 0 < ε) (hp : Moment.Contractive P)
    (hr : Cost (hankel v - P*hankel v) (ε^2))
    (hw : ∀ s, 1 ≤ s → s ≤ k →
      (∀ H : Op Z d, Moment.Contractive H →
        en (read (P*H) (concat f f) (s+s)) ≤ ε^2*(1+Angle.mass H)) ∨
      (∀ H : Op Z d, Moment.Contractive H → (∀ i, H (empty _ _) i = 0) →
        en (read H (concat f f) (s+s)) ≤ ε)) :
    |f ⬝ᵥ v|^4 ≤ 2^(10*d^3+30*d^2+10*d+27) * ε := by
  rcases le_total ε 1 with hε|hε
  · obtain ⟨N,hN,hB⟩ := window_length he hε
    have hwin : Window f v k N ε := by
      intro s hs hsk j hj
      rcases hw s hs hsk with hpj|hfree
      · have hb := (mul_le_mul_of_nonneg_right (amp_mono hj) he.le).trans hB
        exact (stage_probe v j).unprojected_charge (amp_ge j) he hb hv hf hd (by omega)
          hp hr (hpj _ (stage_probe v j).short)
      exact (hfree _ (stage_probe v j).short (stage_probe v j).empty).trans
        (le_mul_of_one_le_left he.le (one_le_mul_of_one_le_of_one_le (basePrice_ge d) (amp_ge j)))
    exact (inversion_window hd hf hv hc hz hk hkd he hN hwin).trans
      (mul_le_mul_of_nonneg_right (windowConstant_bound d k (by omega)) he.le)
  have hh : (f ⬝ᵥ v)^2 ≤ 1 := (Angle.cs f v).trans
    ((mul_le_of_le_one_right (en_nn _) hv).trans hf)
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
  exact (pow_le_one₀ (sq_nonneg _) hh).trans
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hε)

private theorem even_band_bound {v : Key Z D → ℝ} (hd : d ≤ D) (hD : d+d ≤ D)
    (h : 2*k ≤ d) (hk : 1 ≤ k) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε) (he : 0 < ε)
    (hw : let g := damp Z d L *ᵥ f
          EvenTest z x (concat g g + a • g) k L ε)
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
  refine even_inversion (by omega) ((truncate_en _ h).trans hg)
    ((truncate_en _ _).trans hv') (truncate_central hc _) hg'
    (truncate_degree h (lowBand_degree k _)) le_rfl (he.trans_le hp)
    (squeeze_short h (F_contractive z x)) hr ?_
  intro s hs hsk
  by_cases hneed : Need k L ε (s+s)
  · exact Or.inl (even_measure h hk hf hl ht ha hw s hs hsk hneed)
  right
  intro H hH hzero
  apply (automatic_read h hf hl (by omega) (by omega) hneed H hH hzero).trans
  have hc : ((2*k:ℕ):ℝ) ≤ (d:ℝ) := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (by linarith only [hc,Nat.cast_nonneg (α := ℝ) d]) he.le

private theorem even_pair_bound {v : Key Z D → ℝ} (hd : d ≤ D) (hD : d+d ≤ D)
    (h : 2*k ≤ d) (hk : 1 ≤ k) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (ha : |a| ≤ ε)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hw : let g := damp Z d L *ᵥ f
          EvenTest z x (concat g g + a • g) k L ε)
    (hv : v ∈ space z x) (hv' : en v ≤ 1)
    (hv'' : (D+1)*en (above (2*k) v) ≤ ε^2) :
    |(damp Z d L *ᵥ f) ⬝ᵥ truncate hd v|^4 ≤
      2^(10*(2*k)^3+30*(2*k)^2+10*(2*k)+40) * ((d:ℝ)+1) * ε := by
  let p := damp Z d L *ᵥ f
  let j := 10*(2*k)^3+30*(2*k)^2+10*(2*k)+27
  have hlo := even_band_bound hd hD h hk hf hz hl ht ha he hw hv hv' hv''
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

/-- A direct bound on the remaining even orders fills out the finite window
at the same price as the full even monitor. -/
theorem even_refit (z : X → Z → ℝ) (x : X)
    (hk : 1 ≤ k) (hkd : 2*k ≤ d) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hl : 2*(k:ℝ) ≤ L) (ht : (2*(k:ℝ)/L)^k ≤ ε) (he : 0 < ε) (he' : ε ≤ 1)
    (R : ℝ) (hR : 1 ≤ R) (hs : ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2)
    (a : ℝ) (ha : |a| ≤ ε)
    (hw : let p := damp Z d L *ᵥ f
          EvenTest z x (concat p p + a • p) k L ε) :
    ∃ g : Key Z (d+d) → ℝ,
      g (empty Z (d+d)) = 0 ∧
      (∀ i, Jet.eval (R • (z i-z x)) ⬝ᵥ g =
        Jet.eval (z i-z x) ⬝ᵥ (damp Z d L *ᵥ f)) ∧
      en g ^ 2 ≤ 2^(10*(2*k)^3+30*(2*k)^2+10*(2*k)+40) * ((d:ℝ)+1) * ε := by
  let p := damp Z d L *ᵥ f
  let r := fun _ : Z => R
  have hd : d ≤ d+d := by omega
  have hr : ScaleOK r (2*k) (d+d) ε := scale_constant R hR hs
  refine ⟨refit z x r p,(refit_empty hd z x hr.1 p).trans ((damp_empty L f).trans hz),
    fun i => ?_,?_⟩
  · rw [smul_sub]
    exact refit_eval hd z x i hr.1 p
  apply en_pairing_bound _ (refit_mem _ _ _ _) (by positivity)
  intro v hv hv'
  rw [refit_pair hd z x r p hv]
  exact even_pair_bound hd le_rfl hkd hk hf hz hl ht ha he he' hw
    (attenuate_space hr.1 z x hv) ((attenuate_en hr.1 v).trans hv')
    (attenuate_tail hr v hv')

/-- For order `s+s` the squared damping exponent is `4*s`. At and above
the threshold `k`, the input tail hypothesis already pays for that order. -/
theorem even_cover {T : Finset ℕ} (hk : 1 ≤ k) (hd : 2*k ≤ d)
    (hT : ∀ s : ℕ, 1 ≤ s → 4*s < k → s+s ∈ T) :
    ∃ C : ℝ, NilTest.CoversFits T k d C := by
  refine ⟨2^(10*(2*k)^3+30*(2*k)^2+10*(2*k)+40) * ((d:ℝ)+1), ?_⟩
  intro X Z _ _ z x _ p a L R ε ha hoff hε hl ht hR hr _ hz hn
  dsimp only
  intro _ _ hw
  have hmon : EvenTest z x (NilTest.quad (-a) (damp Z d L *ᵥ p)) k L ε := by
    intro s hs _ hneed
    have hL : 0 < L := (show 0 < 2*(k:ℝ) by positivity).trans_le hl
    have hsk : 4*s < k := by
      by_contra! hge
      exact hneed.not_ge ((pow_le_pow_of_le_one (by positivity)
        (div_le_one_of_le₀ hl hL.le) (by omega)).trans ht)
    simpa only [NilTest.unit_pos] using hw (s+s) (hT s hs hsk)
  obtain ⟨g,_,hg,hcost⟩ := even_refit z x hk hd hn hz hl ht (ha.trans_le hoff) hε R hR hr
    (-a) (by rw [abs_neg,abs_of_pos ha]; exact hoff) hmon
  exact ⟨g,hg,hcost⟩

end LogRank.Horizon
