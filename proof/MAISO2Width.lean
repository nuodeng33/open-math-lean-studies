module

public import O2PalomarNumerals

public import MAISO2Threshold

@[expose] public section

/-! A direct inversion of Equation (3). Below the transition test
the quadratic vertex when it belongs to the nonnegative half, and
otherwise test zero. Above the transition zero alone suffices. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}

def cut (B : ℝ) :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  B/(B+2)
def lowWidth (B δ : ℝ) := 4*(1+B)*δ/(1+δ)^2
def highWidth (B δ : ℝ) := B^2/(B-δ)
def width (B δ : ℝ) :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  if δ ≤ cut B then lowWidth B δ
  else if δ < B/2 then highWidth B δ else 2*B

theorem cut_pos (hb : 0 < B) : 0 < cut B := by unfold cut; positivity
theorem cut_lt (hb : 0 < B) : cut B < B/2 := by
  rw [cut,div_lt_iff₀ (by positivity : 0 < B+2)]
  nlinarith

theorem fits_reflect (h : Fits x y δ) : Fits (-y) (-x) δ := by
  intro t ht
  have hh := h (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [abs_neg] at hh
  linarith

theorem bound_low (hb : 0 < B) (hd : 0 ≤ δ) (hl : δ ≤ cut B)
    (hxy : x < y) (hp : 0 ≤ x+y) (hy : y ≤ B) (h : Fits x y δ) :
    y-x ≤ lowWidth B δ := by
  let d := y-x
  let s := (1+δ)*d/2
  have hd' : 0 < d := sub_pos.mpr hxy
  have hs : 0 ≤ s := by unfold s; positivity
  have ht := (le_div_iff₀ (by positivity : 0 < B+2)).mp hl
  have hu : δ < 1 := by
    by_contra! hh
    nlinarith
  have he : s ≤ d := by unfold s; nlinarith
  rw [lowWidth,le_div_iff₀ (by positivity : 0 < (1+δ)^2)]
  change d * _ ≤ _
  by_cases hh : s ≤ y
  · have hm := h (y-s) ⟨by dsimp [d] at he; linarith,by linarith⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hh),show y-s-x = d-s by unfold d; ring,
      show y-(y-s) = s by ring] at hm
    change (d-s)*s ≤ δ*d*(1+(y-s)) at hm
    apply le_of_mul_le_mul_left _ hd'
    unfold s at hm
    linarith only [hm,mul_nonneg (mul_nonneg hd hd'.le) (sub_nonneg.mpr hy)]
  · have hxy' : d/2 ≤ y := by unfold d; linarith
    have h₀ := h 0 ⟨by dsimp [d] at he; linarith,by linarith⟩
    rw [abs_zero,show 0-x = d-y by unfold d; ring] at h₀
    change (d-y)*(y-0) ≤ δ*d*(1+0) at h₀
    have h₁ : (d-s)*s ≤ δ*d := by
      nlinarith [mul_nonneg (show 0 ≤ s-y by linarith) (show 0 ≤ s+y-d by linarith)]
    have h₂ : d*(1-δ)*(1+δ) ≤ 4*δ := by
      apply le_of_mul_le_mul_left _ hd'
      unfold s at h₁
      linarith
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
    linarith only [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ 1+δ),
      mul_le_mul_of_nonneg_left ht hd]

theorem bound_high (hb : 0 < B) (hd : 0 ≤ δ) (hu : δ < B/2)
    (hxy : x < y) (hp : 0 ≤ x+y) (hy : y ≤ B) (h : Fits x y δ) :
    y-x ≤ highWidth B δ := by
  rw [highWidth,le_div_iff₀ (by linarith : 0 < B-δ)]
  by_cases hx : x ≤ 0
  · have h₀ := h 0 ⟨hx,by linarith⟩
    rw [abs_zero] at h₀
    nlinarith [mul_nonneg (show 0 ≤ B+x by linarith) (sub_nonneg.mpr hy)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) hd,
      mul_le_mul_of_nonneg_left hy hb.le]

theorem bound_width (hb : 0 < B) (hd : 0 ≤ δ) (hxy : x < y)
    (hx : -B ≤ x) (hy : y ≤ B) (h : Fits x y δ) :
    y-x ≤ width B δ := by
  have aux (a c : ℝ) (hac : a < c) (hp : 0 ≤ a+c)
      (ha : -B ≤ a) (hc : c ≤ B) (hf : Fits a c δ) : c-a ≤ width B δ := by
    unfold width
    split
    · exact bound_low hb hd ‹_› hac hp hc hf
    split
    · exact bound_high hb hd ‹_› hac hp hc hf
    · linarith
  rcases le_total 0 (x+y) with hp|hp
  · exact aux x y hxy hp hx hy h
  · have hh := aux (-y) (-x) (by linarith) (by linarith) (by linarith) (by linarith)
      (fits_reflect h)
    linarith

#print axioms bound_width

end
end MAIS.O2.Scalar
