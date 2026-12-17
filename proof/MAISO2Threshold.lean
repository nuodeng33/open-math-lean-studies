module

public import MAISO2GameLimit
public import MAISO2FourProfiles

@[expose] public section

/-! §5, the one-dimensional threshold description. A real slope and
intercept need only belong to the closed ℓ¹ ball. At a threshold t
the largest possible absolute slope is 1/(1+|t|). -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}

def Fits (x y δ : ℝ) :=
  ∀ t ∈ Icc x y, (t-x)*(y-t) ≤ δ*(y-x)*(1+|t|)

def Shares (x y a c δ : ℝ) :=
  ∃ p ∈ Icc (0:ℝ) 1, scalarRegret (a*x+c) p ≤ δ ∧ scalarRegret (a*y+c) p ≤ δ

theorem shares_pos {u v : ℝ} (hu : u < 0) (hv : 0 < v) :
    (∃ p ∈ Icc (0:ℝ) 1, scalarRegret u p ≤ δ ∧ scalarRegret v p ≤ δ) ↔
      -u*v ≤ δ*(v-u) := by
  have he (p : ℝ) :
      scalarRegret u p ≤ δ ∧ scalarRegret v p ≤ δ ↔ worstRegret (-u) v p ≤ δ := by
    rw [worstRegret,max_le_iff,scalarRegret,scalarRegret,max_eq_left hu.le,max_eq_right hv.le]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  have hh := commonRegret_exact (neg_pos.mpr hu) hv
  rw [show v-u = -u+v by ring,← div_le_iff₀ (add_pos (neg_pos.mpr hu) hv)]
  constructor
  · rintro ⟨p,_,hp⟩
    exact (hh.2 p).trans ((he p).mp hp)
  · intro h
    obtain ⟨p,hp,hp'⟩ := hh.1
    exact ⟨p,hp,(he p).mpr (hp'.trans_le h)⟩

theorem sharing_positive (hxy : x ≤ y) (hd : 0 ≤ δ)
    (hf : Fits x y δ) (ha : 0 ≤ a) (hc : |a|+|c| ≤ 1) : Shares x y a c δ := by
  have hle := add_le_add_left (mul_le_mul_of_nonneg_left hxy ha) c
  by_cases hl : 0 ≤ a*x+c
  · have hr : 0 ≤ a*y+c := by linarith
    exact ⟨1,by norm_num,by simpa [scalarRegret,max_eq_right hl] using hd,
      by simpa [scalarRegret,max_eq_right hr] using hd⟩
  by_cases hr : a*y+c ≤ 0
  · exact ⟨0,by norm_num,by simpa [scalarRegret,max_eq_left (le_of_not_ge hl)] using hd,
      by simpa [scalarRegret,max_eq_left hr] using hd⟩
  have hp : 0 < a := lt_of_le_of_ne ha (by rintro rfl; simp at hl hr; linarith)
  let t := -c/a
  have ht : t ∈ Icc x y := ⟨(le_div_iff₀ hp).mpr (by linarith),
    (div_le_iff₀ hp).mpr (by linarith)⟩
  have he : a*t = -c := mul_div_cancel₀ _ hp.ne'
  have hu : a*(1+|t|) ≤ 1 := by
    rw [mul_add,mul_one,←abs_of_pos hp,←abs_mul]
    rw [he,abs_neg]; exact hc
  apply (shares_pos (lt_of_not_ge hl) (lt_of_not_ge hr)).mpr
  calc
    _ = a*a*((t-x)*(y-t)) := by rw [show c = -(a*t) by linarith]; ring
    _ ≤ a*a*(δ*(y-x)*(1+|t|)) := mul_le_mul_of_nonneg_left (hf t ht) (by positivity)
    _ = (δ*(y-x)*a)*(a*(1+|t|)) := by ring
    _ ≤ _ := by
      have hm := mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hxy)) ha) hu
      linarith

theorem sharing (hxy : x ≤ y) (hd : 0 ≤ δ)
    (hf : Fits x y δ) (hc : |a|+|c| ≤ 1) : Shares x y a c δ := by
  rcases le_total 0 a with ha|ha
  · exact sharing_positive hxy hd hf ha hc
  · obtain ⟨p,hp,hl,hr⟩ := sharing_positive hxy hd hf (neg_nonneg.mpr ha)
      (show |-a|+|-c| ≤ 1 by simpa using hc)
    have he (z : ℝ) : scalarRegret (a*z+c) (1-p) = scalarRegret (-a*z + -c) p := by
      unfold scalarRegret
      rcases le_total 0 (a*z+c) with hz|hz
      · rw [max_eq_right hz,max_eq_left (by linarith : -a*z + -c ≤ 0)]; ring
      · rw [max_eq_left hz,max_eq_right (by linarith : 0 ≤ -a*z + -c)]; ring
    exact ⟨1-p,⟨by linarith [hp.2],by linarith [hp.1]⟩,by rwa [he],by rwa [he]⟩

theorem critical (hxy : x ≤ y) (hd : 0 ≤ δ) (ht : t ∈ Icc x y)
    (hs : Shares x y (1/(1+|t|)) (-t/(1+|t|)) δ) :
    (t-x)*(y-t) ≤ δ*(y-x)*(1+|t|) := by
  have hp : 0 < 1+|t| := by positivity
  have hn := mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hxy)) hp.le
  rcases eq_or_lt_of_le ht.1 with h|hl
  · simpa [h] using hn
  rcases eq_or_lt_of_le ht.2 with h|hr
  · simpa [h] using hn
  have h (z : ℝ) : 1/(1+|t|)*z + -t/(1+|t|) = (z-t)/(1+|t|) := by
    field_simp
    ring
  unfold Shares at hs
  rw [h,h] at hs
  have h' := (shares_pos (div_neg_of_neg_of_pos (by linarith : x-t < 0) hp)
    (div_pos (by linarith : 0 < y-t) hp)).mp hs
  field_simp at h'
  linarith

#print axioms sharing
#print axioms critical

end
end MAIS.O2.Scalar
