import DyadicJet
import Ch10Closure.OneDirectionModel
namespace Ch10Closure.OneDirection
open ChapterSixVolume
noncomputable section
abbrev Ivl:=DyadicIvl
def scaleI : ℤ := 2^384
theorem scaleI_pos : 0<scaleI := by decide +kernel
theorem ineg_sound {x:ℝ} {I:Ivl} (h:I.Holds scaleI x) : I.neg.Holds scaleI (-x) := by
  unfold DyadicIvl.Holds DyadicIvl.neg at *; push_cast; constructor <;> linarith [h.1,h.2]
theorem invPos_sound {x:ℝ} {I J:Ivl} (hx:I.Holds scaleI x) (hpos:0<I.lo)
    (jlo:0≤J.lo) (jhi:0≤J.hi) (hlo:J.lo*I.hi≤scaleI*scaleI) (hhi:scaleI*scaleI≤J.hi*I.lo) : J.Holds scaleI x⁻¹ := by
  have hS:0<(scaleI:ℝ):=by exact_mod_cast scaleI_pos
  have hp:0<(I.lo:ℝ):=by exact_mod_cast hpos
  have hxpos:0<x:=by
    have hprod:0<(scaleI:ℝ)*x:=hp.trans_le hx.1
    exact pos_of_mul_pos_right hprod hS.le
  have h1: (J.lo:ℝ)*((scaleI:ℝ)*x)≤(scaleI:ℝ)*(scaleI:ℝ) :=
    (mul_le_mul_of_nonneg_left hx.2 (by exact_mod_cast jlo)).trans (by exact_mod_cast hlo)
  have h2: (scaleI:ℝ)*(scaleI:ℝ)≤(J.hi:ℝ)*((scaleI:ℝ)*x) :=
    (show (scaleI:ℝ)*scaleI ≤ (J.hi:ℝ)*I.lo by exact_mod_cast hhi).trans (mul_le_mul_of_nonneg_left hx.1 (by exact_mod_cast jhi))
  have h1':(J.lo:ℝ)*x≤scaleI:=by apply le_of_mul_le_mul_left ?_ hS; nlinarith only [h1]
  have h2':(scaleI:ℝ)≤(J.hi:ℝ)*x:=by apply le_of_mul_le_mul_left ?_ hS; nlinarith only [h2]
  exact ⟨by simpa only [div_eq_mul_inv] using (le_div_iff₀ hxpos).mpr h1',by simpa only [div_eq_mul_inv] using (div_le_iff₀ hxpos).mpr h2'⟩
theorem invNeg_sound {x:ℝ} {I J:Ivl} (hx:I.Holds scaleI x) (hpos:0<I.neg.lo)
    (jlo:0≤J.neg.lo) (jhi:0≤J.neg.hi) (hlo:J.neg.lo*I.neg.hi≤scaleI*scaleI) (hhi:scaleI*scaleI≤J.neg.hi*I.neg.lo) : J.Holds scaleI x⁻¹ := by
  have h:=ineg_sound (invPos_sound (ineg_sound hx) hpos jlo jhi hlo hhi)
  simpa [DyadicIvl.neg,DyadicIvl.Holds] using h
#print axioms invPos_sound
#print axioms invNeg_sound
end
end Ch10Closure.OneDirection
