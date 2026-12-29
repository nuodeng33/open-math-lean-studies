module

public import LogRank.BlockFourthTest

/-! An exceptional matrix requires only one exceptional direction at each row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockFourth

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm BlockMoment PairLaw
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] [Fintype Y]
  {f : X → Y → Bool} {a : X → I → ℝ} {B : Y → I → ℝ} {x : X}
variable [Fintype J] {E : J → Matrix I I ℝ} {H : Matrix I I ℝ}

omit [Fintype J] in
theorem estimate (ha : Chart f a B h) (v : I → ℝ)
    (hh : mean (fun y => (test (BlockMoment.slice f B x v) (B y))^2) ≤ k*mass (BlockMoment.slice f B x v)) :
    mass (BlockMoment.slice f B x v) ≤ k*(v ⬝ᵥ v) := by
  let M := BlockMoment.slice f B x v
  have hv := PairMoment.cs_avg (fun y => Paths.signed f x y * (v ⬝ᵥ B y))
    (fun y => test M (B y))
  rw [← dual M v,dot_self] at hv
  have he : mean (fun y => (Paths.signed f x y * (v ⬝ᵥ B y))^2) = v ⬝ᵥ v := by
    simp_rw [mul_pow,_root_.LogRank.Angle.sign_square,one_mul,sq]
    exact ha.iso _ _
  rw [he] at hv
  have hb := hv.trans (mul_le_mul_of_nonneg_left hh (Angle.nn v))
  by_cases hm : mass M = 0
  · rw [show mass (BlockMoment.slice f B x v) = 0 from hm]
    exact mul_nonneg (Nat.cast_nonneg _) (Angle.nn v)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (mass_nn _) (Ne.symm hm))
  rw [← sq, mul_assoc, mul_left_comm]
  exact hb

omit [Fintype J] in
theorem Fourth.low (hf : Fourth B E k) (ha : Chart f a B h) (hp : Project H)
    (he : ∀ j, H *ᵥ direction f B x (E j) = direction f B x (E j)) :
    Low f B x H k := by
  intro v
  apply le_trans _ (mul_le_mul_of_nonneg_left (hp.erase v) (Nat.cast_nonneg (α := ℝ) k))
  apply estimate ha
  apply hf
  intro j
  rw [align,form,transpose_sub,transpose_one,hp.1,sub_mulVec,one_mulVec,he j,sub_self,zero_dotProduct]

end LogRank.BlockFourth
