module

public import StructureCompetition.BinaryMode.RateBasics
public import StructureCompetition.BinaryMode.OrbitLaw
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Cubic descent at every nonglobal tensor, on its own Frobenius sphere. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

section Smooth
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem smooth_energy {A : ℝ → E →L[ℝ] F} (hd : DifferentiableAt ℝ A 0) :
    DifferentiableAt ℝ (fun t => energy (A t)) 0 := by
  let b := stdOrthonormalBasis ℝ E
  simp_rw [energy_basis _ b]
  apply DifferentiableAt.fun_sum
  intro i _
  exact DifferentiableAt.norm_sq ℝ (hd.clm_apply (differentiableAt_const (b i)))

theorem smooth_radial {A : ℝ → E →L[ℝ] F} (hd : DifferentiableAt ℝ A 0)
    (ha : A 0 ≠ 0) (r : ℝ) :
    DifferentiableAt ℝ (fun t => (r/Real.sqrt (energy (A t))) • A t) 0 := by
  have he := (energy_zero_iff _).not.mpr ha
  have hs := (smooth_energy hd).sqrt he
  have hp : Real.sqrt (energy (A 0)) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (energy_nonneg _) (Ne.symm he))).ne'
  exact ((differentiableAt_const r).div hs hp).smul hd
end Smooth

variable {m n : ℕ} {T S : Tensor m n}

theorem radial_improvement (hn : 0<n) (ht : T≠0) (hs : spectral S=1)
    (hbase : (frobenius T/frobenius S) • S=T) (hval : ratio S=ratio T)
    {A : ℝ → Tensor m n} (h₀ : A 0=S) (hd : DifferentiableAt ℝ A 0)
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), Feasible (A t))
    {p : ℕ} (hp : p≤3) {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), t^p * f t ≤ energy (A t)-energy S) (hpos : 0<f 0) :
    CubicImprovement T := by
  have ha : A 0≠0 := by
    rw [h₀]
    intro hz
    have he := hs
    obtain ⟨x,y,_,_,hh⟩ := exists_contact hn S
    rw [he,hz] at hh
    simp at hh
  let R := fun t => (frobenius T/frobenius (A t)) • A t
  have hr : R 0=T := by unfold R;rw [h₀,hbase]
  have hr' : DifferentiableAt ℝ R 0 := smooth_radial hd ha _
  have hs' : 0<frobenius S := h₀ ▸ frobenius_pos ha
  have hT := frobenius_pos ht
  have hR : ContinuousAt (fun t => frobenius (A t)) 0 := (smooth_energy hd).continuousAt.sqrt
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<frobenius (A t) ∧ frobenius (A t) < 2*frobenius S := by
    have h₁ := hR.eventually (lt_mem_nhds (frobenius_pos ha))
    have h₂ := hR.eventually (gt_mem_nhds
      (show frobenius (A 0)<2*frobenius S by rw [h₀];linarith only [hs']))
    exact (h₁.and h₂).filter_mono nhdsWithin_le_nhds
  have hc' : ∀ᶠ t in 𝓝[>] (0:ℝ), f 0/2 < f t :=
    (hc.eventually (lt_mem_nhds (half_lt_self hpos))).filter_mono nhdsWithin_le_nhds
  refine curve_budget hn hr hr' (show 0<f 0/2/(6*frobenius S^3) by positivity) ?_
  filter_upwards [hev,hc',hf,he,Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t hv hc'' hfe hg ht'
  have hsc : 0<frobenius T/frobenius (A t) := div_pos hT hv.1
  have heq : frobenius (R t)=frobenius T := by
    rw [show R t=_ from rfl,frobenius_scale,abs_of_pos hsc,div_mul_cancel₀ _ hv.1.ne']
  have hne : R t≠0 := by
    intro hz
    rw [hz,frobenius,(energy_zero_iff _).mpr rfl,Real.sqrt_zero] at heq
    exact hT.ne heq
  refine ⟨hne,heq,?_⟩
  have hlow : t^3*(f 0/2) ≤ energy (A t)-energy S :=
    (mul_le_mul (pow_le_pow_of_le_one ht'.1.le ht'.2 hp) hc''.le (half_pos hpos).le
      (pow_nonneg ht'.1.le p)).trans hg
  have hq := ratio_gain hs' hv.1 hs hfe hv.2.le
    (mul_nonneg (pow_nonneg ht'.1.le 3) (half_pos hpos).le) hlow
  rw [show R t=(frobenius T/frobenius (A t)) • A t from rfl,ratio_scale hn hsc.ne']
  rw [hval] at hq
  exact hq.trans_eq (by ring)

theorem cubic_descent (hn : 0<n) (hm : n≤m) (ht : T≠0)
    (ng : ¬GlobalMinimum T) : CubicImprovement T := by
  let S := (spectral T)⁻¹ • T
  have hs : spectral S=1 := spectral_normalized hn ht
  have hp := spectral_pos hn ht
  have hbase : (frobenius T/frobenius S) • S=T := by
    unfold S
    rw [frobenius_scale,abs_of_pos (inv_pos.mpr hp),smul_smul,
      ←mul_div_right_comm,mul_comm (frobenius T),div_self (by have h := frobenius_pos ht;positivity),one_smul]
  have hval : ratio S=ratio T := ratio_scale hn (inv_ne_zero hp.ne') T
  by_contra h
  have q : ThirdOrder S := by
    intro A h₀ hd hf p he f hc hg
    exact not_lt.mp (fun hpos => h (radial_improvement hn ht hs hbase hval h₀ hd hf he hc hg hpos))
  exact ng (global_of_normalized hn hm ht (third_energy hn hm hs q))

end
end StructureCompetition.BinaryMode
