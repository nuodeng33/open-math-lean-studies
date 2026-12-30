import TwinDifference

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I]

def bitTarget (x : I → Bool) : ℝ :=
  if orientationBit x = 1 then 1 else 0

def faceSum (f : (I → Bool) → ℝ) :=
  ∃ g : I → (I → Bool) → ℝ, (∀ i z, g i (sheetFlip i z) = g i z) ∧
    ∀ z, f z = ∑ i, g i z

theorem includes_constant [Nonempty I] (a : ℝ) : faceSum (I := I) (fun _ => a) := by
  obtain ⟨j⟩ := ‹Nonempty I›
  exact ⟨fun i _ => if i=j then a else 0, fun _ _ => rfl,by simp⟩

theorem zero_contrast {f : (I → Bool) → ℝ} (h : faceSum f) : contrast f = 0 := by
  obtain ⟨g,hg,r⟩ := h
  rw [funext r]
  exact faces_zero g (fun i => ⟨i,hg i⟩)

theorem centered [Nonempty I] {f : (I → Bool) → ℝ} :
    contrast (fun z => f z - 1/2) = contrast f := by
  have h := zero_contrast (includes_constant (I := I) (1/2))
  unfold contrast at *
  simp only [mul_sub,Finset.sum_sub_distrib,h,sub_zero]

omit [DecidableEq I] in
theorem centered_pos {x : I → Bool} {t : ℝ} (h : |bitTarget x - t| < 1/2) :
    0 < (↑(orientationBit x : ℤ) : ℝ) * (t - 1/2) := by
  rcases Int.units_eq_one_or (orientationBit x) with hz|hz
  · have hw := (abs_lt.mp h).2
    simp [bitTarget,hz] at hw ⊢
    linarith
  · have hw := (abs_lt.mp h).1
    simp [bitTarget,hz] at hw ⊢
    linarith

theorem strict_signal [Nonempty I] {f : (I → Bool) → ℝ}
    (h : ∀ z, |bitTarget z - f z| < 1/2) : 0 < contrast f := by
  rw [← centered]
  exact Finset.sum_pos (fun z _ => centered_pos (h z)) Finset.univ_nonempty

theorem boundary [Nonempty I] (r : ℝ) :
    (∃ f : (I → Bool) → ℝ, faceSum f ∧ ∀ z, |bitTarget z - f z| ≤ r) ↔
    1/2 ≤ r := by
  constructor
  · rintro ⟨f,hf,he⟩
    by_contra! h
    exact (strict_signal (f := f) (fun z => (he z).trans_lt h)).ne' (zero_contrast hf)
  · intro hr
    refine ⟨fun _ => 1/2,includes_constant _,fun z => ?_⟩
    apply le_trans _ hr
    unfold bitTarget
    split <;> norm_num

end
end RulingTrace
