import QuietCut

namespace QuietSlope
open Finset JointSlope
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}

theorem slices (hd : twoLayers E) (hw : ∀ i, 0 < w i)
    (hm : semistable E (fun i => w i * s i))
    (hs : ∀ i j, E i j → t i=t j ∨ s i=s j)
    (S : Finset I) (hS : ∀ i j, t i = t j → i ∈ S → j ∈ S) :
    ∑ i ∈ S, w i * s i = 0 := by
  classical
  have h0 (i j : I) (he : E i j) (ht : t i ≠ t j) : w j*s j=0 := by
    have h₁ := sourceLe hm i (fun k hf => hd k i j hf he)
    have h₂ := sink hm j (fun k hf => hd i j k he hf)
    have h' : 0 ≤ s i := nonneg_of_mul_nonneg_right h₁ (hw i)
    rw [(hs i j he).resolve_left ht] at h'
    exact le_antisymm h₂ (mul_nonneg (hw j).le h')
  have hA := restricted hm hd S fun i j he hi hj =>
    h0 i j he (fun h => hj (hS _ _ h hi))
  have hB := restricted hm hd Sᶜ fun i j he hi hj =>
    h0 i j he (fun h => hj (mem_compl.mpr (fun x => mem_compl.mp hi (hS _ _ h.symm x))))
  have hh := sum_add_sum_compl S (fun i => w i*s i)
  rw [hm.1] at hh
  linarith

theorem weakOrthogonal (hd : twoLayers E) (hw : ∀ i, 0 < w i)
    (hm : semistable E (fun i => w i*s i))
    (hs : ∀ i j, E i j → t i=t j ∨ s i=s j) :
    ∑ i, w i*s i*t i = 0 := by
  classical
  let T := univ.image t
  calc
    _ = ∑ i, ∑ v ∈ T, if t i=v then w i*s i*v else 0 := by
      apply sum_congr rfl
      intro i hi
      have h : t i ∈ T := mem_image_of_mem _ hi
      simp [h]
    _ = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro v _
      rw [←sum_filter,←sum_mul,slices hd hw hm hs _ ?_,zero_mul]
      intro i j h hi
      exact mem_filter.mpr ⟨mem_univ _,h.symm.trans (mem_filter.mp hi).2⟩

theorem allRatios (hd : twoLayers E) (hw : ∀ i, 0 < w i)
    (hm : ∀ c : ℝ, 0<c → semistable E (fun i => w i*(s i+c*u i)))
    (hs : ∀ i j, E i j → t i=t j ∨ s i=s j) :
    ∑ i, w i * (s i*t i) = 0 := by
  have he := weakLimit (m:=fun i => w i*s i) (u:=fun i => w i*u i) (E:=E)
    (fun c hc => by simpa only [mul_add,mul_left_comm (w _) c] using hm c hc)
  simpa only [mul_assoc] using weakOrthogonal hd hw he hs

end
end QuietSlope
