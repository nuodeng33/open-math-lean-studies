import TwinRowsBasis

namespace TwinRows

open Finset Function Filter Topology
open scoped Classical

variable {P I J H : Type*} [AddCommGroup H] [Module ℝ H]
  (f : P → H →ₗ[ℝ] ℝ) (a : P → ℝ)

variable [Fintype P] (blk : P → J)

def integral : Prop := ∀ z j, Int.fract (∑ i ∈ fibre blk j, read f a z i) = 0

theorem integral_zero (h : integral f a blk) : cancels blk f := by
  intro j
  let g := ∑ i ∈ fibre blk j, f i
  change g = 0
  by_contra hne
  obtain ⟨z,hz⟩ := normalized g hne
  have hconst : Int.fract (∑ i ∈ fibre blk j, a i) = 0 := by
    simpa only [read,map_zero,add_zero] using h 0 j
  obtain ⟨k,hk⟩ := Int.fract_eq_zero_iff.mp hconst
  have hs := h (((1:ℝ)/2) • z) j
  simp only [read,sum_add_distrib,← LinearMap.sum_apply] at hs
  change Int.fract ((∑ i ∈ fibre blk j, a i) + g (((1:ℝ)/2) • z)) = 0 at hs
  rw [← hk,Int.fract_intCast_add,map_smul,hz,smul_eq_mul,mul_one] at hs
  exact (cross_pos (t := 1/2) (by norm_num) (by norm_num)).2 hs

omit [Fintype P] in
theorem valid_of_point {z₀ : H} (h0 : allowed f a z₀) : valid f a := by
  intro i hi
  simpa [read,hi] using h0 i

theorem two_bases [Fintype I] [Fintype J] (z : I → P) {z₀ : H}
    (h0 : allowed f a z₀) (hf : flat f a) (hc : integral f a blk)
    (hi : LinearIndependent ℝ (f ∘ z)) :
    (∃ y : Bool → I → P, success blk f (f ∘ z) y ℝ ∧
        (∀ i, ∃ b, y b i = z i) ∧
        (∀ b i, ∃ t : ℝ, t ≠ 0 ∧ f (y b i) = t • f (z i))) ∧
    Fintype.card I ≤ ∑ j, (fibre blk j).card / 2 :=
  both f a blk z (valid_of_point f a h0) hf (integral_zero f a blk hc) hi

end TwinRows
