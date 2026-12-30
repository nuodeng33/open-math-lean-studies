import TwinBasis

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I]

theorem contrast_sum (f : (I → Bool) → ℝ) :
    contrast f = ∑ z, parity z * f z := rfl

theorem residual (f g : (I → Bool) → ℝ) :
    contrast (fun z => f z - g z) = contrast f - contrast g := by
  simp only [contrast_sum,mul_sub,sum_sub_distrib]

theorem normal (a : ℝ) :
    contrast (I := I) (fun z => parity z * a) = (Fintype.card (I → Bool) : ℝ) * a := by
  simp [contrast_sum,← mul_assoc,parity_sq, nsmul_eq_mul]

theorem remove_top (f : (I → Bool) → ℝ) :
    faceSum (fun z => f z - parity z * (contrast f / (Fintype.card (I → Bool) : ℝ))) := by
  obtain ⟨g,hg,hf⟩ := split_faces f univ
  obtain ⟨a,ha⟩ := last_coefficient g hg
  have h := zero_contrast hf
  rw [residual,funext ha,normal,sub_eq_zero] at h
  rw [h,mul_div_cancel_left₀ _ (by positivity)]
  rwa [funext ha] at hf

theorem face_iff (f : (I → Bool) → ℝ) : faceSum f ↔ contrast f = 0 := by
  refine ⟨zero_contrast,fun h => ?_⟩
  simpa [h] using remove_top f

theorem risk (f : (I → Bool) → ℝ) (r : ℝ) :
    (∃ g, faceSum g ∧ ∀ z, |f z - g z| ≤ r) ↔
      |contrast f| ≤ (Fintype.card (I → Bool) : ℝ) * r := by
  constructor
  · rintro ⟨g,hg,he⟩
    have hs : contrast f = ∑ z, parity z * (f z - g z) := by
      simpa [residual,zero_contrast hg] using contrast_sum (fun z => f z - g z)
    rw [hs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hm := sum_le_sum (s := univ) (fun z _ => he z)
    simp only [abs_mul,parity_abs,one_mul]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using hm
  · intro h
    refine ⟨_,remove_top f,fun z => ?_⟩
    rw [sub_sub_cancel,abs_mul,parity_abs,one_mul,abs_div,abs_of_pos (show (0 : ℝ) < Fintype.card (I → Bool) by positivity),
      div_le_iff₀ (by positivity),mul_comm r]
    exact h

end
end RulingTrace
