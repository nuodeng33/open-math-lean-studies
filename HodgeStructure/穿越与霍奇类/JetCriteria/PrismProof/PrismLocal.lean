import PrismInfinity
import PrismRank

noncomputable section
namespace Prism
open Module
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder I]
variable (g : I → V ≃ₗ[K] V)

theorem double_move (i : I) {v : I → V} (hv : v ∈ chord g)
    (hi : ∀ x ∈ level g i, g i x = x) :
    move g i (move g i v) = v := by
  have hv' := same_level g (chord_levels g hv i)
  have h : hit g i (move g i v) = -hit g i v := by
    change (g i).symm (move g i v i) = _
    rw [move_self]
    apply (g i).injective
    rw [LinearEquiv.apply_symm_apply,map_neg]
    exact congrArg Neg.neg (hi _ hv').symm
  have e : row g i (hit g i (move g i v)) = -row g i (hit g i v) := by
    rw [h]
    exact map_neg (rowMap g i) _
  rw [move,e,move]
  abel

theorem nil_jump (i : I) {v : I → V} (hv : v ∈ chord g)
    (hi : ∀ x ∈ level g i, g i x = -x) :
    move g i (move g i v - v) - (move g i v - v) = 0 := by
  have he : hit g i (move g i v) = hit g i v := by
    change (g i).symm (move g i v i) = _
    rw [move_self]
    apply (g i).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (hi _ (same_level g (chord_levels g hv i))).symm
  have e : hit g i (move g i v - v) = 0 := by rw [map_sub,he,sub_self]
  have hz : row g i 0 = 0 := map_zero (rowMap g i)
  rw [move,e,hz,add_zero,sub_self]

end Prism
