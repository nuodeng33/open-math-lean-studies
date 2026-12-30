module

public import LogRank.BrookSymmCenter

/-! Weighted concatenation and its pairings with permutation-invariant words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d : ℕ} {v : Coef Z d}

open Sobolev

theorem down_central (hv : central v) : central (down Z d *ᵥ v) := by
  intro a b h
  rw [down_read,down_read,h.length_eq,hv _ _ h]

theorem up_central (hv : central v) : central (up Z d *ᵥ v) := by
  intro a b h
  rw [up_read,up_read,h.length_eq,hv _ _ h]

theorem center_kernel (hv : central v) : center Z d * kernel v = kernel v := by
  apply mulVec_injective
  funext x
  rw [← mulVec_mulVec,kernel,← mulVec_mulVec,← mulVec_mulVec,
    center_fixed (up_central (hv.hankel _))]
  apply clean_of
  rw [up_read,hankel_out,mul_zero]

theorem link_pair (x y : Coef Z d) :
    Arc.link Z d *ᵥ Moment.tens x y =
      down Z d *ᵥ concat (clean (up Z d *ᵥ x)) (clean (up Z d *ᵥ y)) := by
  rw [Arc.link,blend_pair,shared_pair,down_symm]

theorem link_cost : Cost (Arc.link Z d) 8 := by
  have h := blend_bound (show Moment.Contractive (1 : Op Z d) from by
    intro x
    rw [Moment.test,one_mulVec])
  rw [Matrix.mul_one] at h
  exact h

theorem link_assoc (x y z : Coef Z d) :
    Arc.link Z d *ᵥ Moment.tens (Arc.link Z d *ᵥ Moment.tens x y) z =
    Arc.link Z d *ᵥ Moment.tens x (Arc.link Z d *ᵥ Moment.tens y z) := by
  have h₀ (u w : Coef Z d) : concat (clean u) (clean w) (empty Z d) = 0 := by
    rw [concat_nil,clean_nil,zero_mul]
  have hd (u : Coef Z d) : up Z d *ᵥ down Z d *ᵥ u = u := by
    rw [mulVec_mulVec,left,one_mulVec]
  simp only [link_pair,hd,clean_of (h₀ _ _)]
  rw [concat_assoc]

theorem link_swap (hv : central v) (x y : Coef Z d) :
    v ⬝ᵥ (Arc.link Z d *ᵥ Moment.tens x y) =
    v ⬝ᵥ (Arc.link Z d *ᵥ Moment.tens y x) := by
  rw [link_pair,link_pair,adjoint,adjoint (down Z d) v,down_symm]
  exact (down_central hv).swap _ _

theorem link_slide (v x y : Coef Z d) :
    v ⬝ᵥ (Arc.link Z d *ᵥ Moment.tens x y) =
    x ⬝ᵥ (up Z d *ᵥ hankel (down Z d *ᵥ v) *ᵥ clean (up Z d *ᵥ y)) := by
  rw [link_pair,adjoint,down_symm,adjoint (up Z d),up_symm,hankel_dot]

theorem link_center_left (hv : central v) (x y : Coef Z d) :
    v ⬝ᵥ (Arc.link Z d *ᵥ Moment.tens (center Z d *ᵥ x) y) =
    v ⬝ᵥ (Arc.link Z d *ᵥ Moment.tens x y) := by
  rw [link_slide,link_slide v x,dotProduct_comm (center Z d *ᵥ x),dotProduct_comm x]
  apply center_left (up_central ((down_central hv).hankel _))
  rw [up_read,hankel_out,mul_zero]

theorem link_center_right (hv : central v) (x y : Coef Z d) :
    v ⬝ᵥ (Arc.link Z d *ᵥ Moment.tens x (center Z d *ᵥ y)) =
    v ⬝ᵥ (Arc.link Z d *ᵥ Moment.tens x y) := by
  rw [link_swap hv,link_center_left hv,link_swap hv]

theorem center_test {x y : Coef Z d}
    (he : ∀ v : Coef Z d, central v → v ⬝ᵥ x = v ⬝ᵥ y) :
    center Z d *ᵥ x = center Z d *ᵥ y := by
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  let z := center Z d *ᵥ x - center Z d *ᵥ y
  change z ⬝ᵥ (_ - _) = 0
  rw [dotProduct_sub,adjoint,adjoint (center Z d) z,center_symm,
    he _ (center_central _),sub_self]

end LogRank.Square.Fast.Brook
