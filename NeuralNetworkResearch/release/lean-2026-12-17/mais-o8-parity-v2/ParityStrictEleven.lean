import ParitySubmass

/-! §5. Surviving negative mass need only admit a *relative* contraction.
    A direct lower bound for J, or a Borel terminal density bounded below
    on an interval, is unnecessary. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed MeasureTheory Real Set Filter
open scoped Topology ENNReal

variable {η b c d δ R ε : ℝ}

theorem dominated_tail (hb : b ∈ Good η) (hbc : b < c) {r : ℝ} (hr : 0 < r) (T : ℝ) :
    ∀ᶠ β : ℝ in atTop, T * exp (-β * c) < r * mass (plus η) β := by
  obtain ⟨K,hK,hm⟩ := mass_lower hb
  have ht := tail_vs_patch hbc (mul_pos hr hK) T
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with β hβ h1
  have hv : (β ^ (3/2:ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_rpow h1 (by norm_num))
  refine hβ.trans_le ?_
  calc
    _ ≤ r*K * exp (-β*b) := by
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hv) (exp_pos _).le
    _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (hm β (zero_lt_one.trans_le h1)) hr.le

theorem strict_eleven {T cp cn : ℝ} {J err : ℝ → ℝ}
    (hpatch : b ∈ Good η) (hbc : b < c) (hcn : 0 < cn) (hgap : cn < cp)
    (herr : Tendsto err atTop (𝓝 0))
    (hbounded : ∀ᶠ β : ℝ in atTop,
     (cp-err β)*J β ≤ mass (plus η) β ∧
     mass (minus η) β ≤ (cn+err β)*J β + T*exp (-β*c)) :
    ∀ᶠ β : ℝ in atTop, mass (minus η) β < mass (plus η) β := by
  let a := (cp-cn)/3
  have ha : 0 < a := by unfold a;linarith
  have hp : 0 < cp-a := by unfold a;linarith
  let k := (cn+a)/(cp-a)
  have hk : 0 < k := div_pos (by positivity) hp
  have hk' : k < 1 := by
    unfold k;rw [div_lt_iff₀ hp]
    unfold a;linarith
  have heq : k*(cp-a) = cn+a := div_mul_cancel₀ _ hp.ne'
  filter_upwards [hbounded, herr.eventually (gt_mem_nhds ha),
    herr.eventually (lt_mem_nhds (neg_lt_zero.mpr hcn)),
    dominated_tail hpatch hbc (sub_pos.mpr hk') T] with β h h₁ h₂ ht
  have hplus : 0 ≤ mass (plus η) β := integral_nonneg fun _ => (exp_pos _).le
  have h0 : (cn+err β)*J β ≤ k*mass (plus η) β := by
    rcases le_total 0 (J β) with hJ|hJ
    · calc
        _ ≤ (cn+a)*J β := mul_le_mul_of_nonneg_right (by linarith) hJ
        _ = k*((cp-a)*J β) := by rw [←mul_assoc,heq]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (by linarith) hJ).trans h.1) hk.le
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hJ).trans (mul_nonneg hk.le hplus)
  exact h.2.trans_lt ((add_lt_add_of_le_of_lt h0 ht).trans_eq (by ring))

theorem excise_mass :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η → RayInput η → ∀ d δ R ε : ℝ, Guarded η d δ →
      0 < δ → 0 < R → 0 < ε → ∃ b c : ℝ, b ∈ Good η ∧ b < c ∧
      ∀ᶠ β : ℝ in atTop, mass (minus η) β ≤
        mass (NegEntry η δ R ε) β + tailConstant c * exp (-β*c) := by
  filter_upwards [excision] with η h
  intro he hr d δ R ε hg hδ hR hε
  obtain ⟨b,c,hb,hbc,_,hf⟩ := h he hr δ R ε hδ hR hε
  exact ⟨b,c,hb,hbc,(eventually_ge_atTop (1:ℝ)).mono fun _ hβ =>
    minus_extra hβ (NegEntry_m ..) (negEntry_sub hg) hf⟩

end MAIS.CoinLine.Parity.Original
