import JetLengthTriple

namespace JetLength

open Finset
variable {K B I J : Type} [Field K] [DecidableEq I]

theorem blend_swap (f g : Faces B I K) : blend f g = blend g f := by
  ext b S
  unfold blend
  refine sum_bij' (fun A _ => S \ A) (fun A _ => S \ A)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => flip_sub (mem_powerset.mp h)) (fun _ h => flip_sub (mem_powerset.mp h)) ?_
  intro A ha
  rw [flip_sub (mem_powerset.mp ha),mul_comm]

theorem blend_three (f g h : Faces B I K) :
    blend (blend f g) h = blend f (blend g h) := by
  ext b S
  unfold blend
  simp_rw [sum_mul, mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2,p.1 \ p.2⟩)
    (fun p _ => ⟨p.1 ∪ p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T,A⟩ ht
    simp only [mem_sigma,mem_powerset] at ht ⊢
    obtain ⟨h1,h2,_⟩ := nested ht.2 ht.1
    exact ⟨h1,h2⟩
  · rintro ⟨U,W⟩ hu
    simp only [mem_sigma,mem_powerset] at hu ⊢
    obtain ⟨h1,h2,_⟩ := side_by_side hu.1 hu.2
    exact ⟨h1,h2⟩
  · rintro ⟨T,A⟩ ht
    simp only [mem_sigma,mem_powerset] at ht
    simp [(nested ht.2 ht.1).2.2.1]
  · rintro ⟨U,W⟩ hu
    simp only [mem_sigma,mem_powerset] at hu
    simp [(side_by_side hu.1 hu.2).2.2]
  · rintro ⟨T,A⟩ ht
    simp only [mem_sigma,mem_powerset] at ht
    simp [(nested ht.2 ht.1).2.2.2, mul_assoc]

end JetLength
