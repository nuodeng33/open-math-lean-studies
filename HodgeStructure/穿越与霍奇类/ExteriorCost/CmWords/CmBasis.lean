import CmBalance

namespace CyclicCM
open Finset
variable {I : Type} [Fintype I] (D : I → I → ℤ) (S : I ≃ I)

theorem parametrization {m : ℕ} (hs : Cycle S m) (h : columns D m)
    (hr : columns (fun i j => D j i) m) (x y : I → ℤ) :
    balanced D x y ↔
    ∃! z : I → ℤ, left S z = x ∧ right D S z = y := by
  constructor
  · intro hb
    let z := unroll S m x (mass y)
    obtain ⟨hm,hl⟩ := build_left S m hs x (mass y) (balanced_mass D S hs h hb)
    refine ⟨z,⟨hl,?_⟩,?_⟩
    · funext i
      have h1 := build D S hs h hr z i
      have h2 := hb i
      have h3 : mass (right D S z) = mass y := (right_mass D S hs h _).trans hm
      have h4 : left S z = x := hl
      unfold rowB at h1 h2
      rw [h3,h4] at h1
      omega
    · rintro z' ⟨e,e'⟩
      change z' = unroll S m x (mass y)
      rw [← e,← e',right_mass D S hs h,recover S m hs]
  · rintro ⟨z,⟨rfl,rfl⟩,-⟩
    exact build D S hs h hr _

variable [DecidableEq I]
def one (j i : I) : ℤ := if i=j then 1 else 0
theorem one_mass (j : I) : mass (one j) = 1 := by simp [mass,one]

theorem left_linear (z : I → ℤ) (i : I) :
    ∑ j, z j * left S (one j) i = left S z i := by
  unfold left neighbors
  simp [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,one,mass]

theorem right_linear (z : I → ℤ) (i : I) :
    ∑ j, z j * right D S (one j) i = right D S z i := by
  unfold right
  simp only [mul_sub,one_mass,mul_one,sum_sub_distrib]
  congr 1
  unfold act
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [mul_left_comm (z _) (D i a)]
  rw [← mul_sum]
  simp [neighbors,one,mul_add,sum_add_distrib]

end CyclicCM
