import KSFinalSnExact

namespace KSFinal
namespace SpinNorm

theorem total_le_mass (x : Bag) : total x ≤ mass x :=
  Finset.sum_le_sum fun _ _ => le_abs_self _

theorem mass_le_total_neg (x : Bag) : -total x ≤ mass x := by
  simpa using total_le_mass (-x)

theorem Cup.four {x y : Bag} (q : Cup 4 x y) : mass x = mass y := by
  induction q with
  | zero => rfl
  | @atom d a b h len =>
    by_cases z : d = 0
    · have e : a = b := by funext i; rw [h.1 i,z,sub_zero]
      rw [e]
    have x := total_of_tied h
    have y := h.2
    have := total_le_mass a
    have := mass_le_total_neg a
    have := total_le_mass b
    have := mass_le_total_neg b
    omega
  | add _ _ u v ih jh => rw [u,v,ih,jh]
  | neg _ ih => simpa using ih
  | dual _ ih => simpa using ih.symm

def allFour : Mask := fun _ => True
def firstTwo : Mask := fun i => i.val ≤ 1

theorem sharp_on_three {i : Slot} (hi : firstTwo i) :
    Tied 1 (comp i i) (duo i i) ∧
    Paid allFour firstTwo 2 (comp i i) (duo i i) ∧
    Cup 6 (comp i i) (duo i i) ∧ ¬ Cup 4 (comp i i) (duo i i) ∧
    (∀ k : ℤ, Paid allFour firstTwo k (comp i i) (duo i i) → 2 ≤ k) := by
  obtain ⟨j, ne, hj⟩ : ∃ j : Slot, i ≠ j ∧ firstTwo j := by
    by_cases h : i = 0
    · exact ⟨1, by rw [h]; decide, by unfold firstTwo; decide⟩
    · exact ⟨0, h, by unfold firstTwo; decide⟩
  obtain ⟨⟨k, p, e⟩, q⟩ := tight_six ne (S := allFour) (fun _ => trivial) hi hj
  norm_num [width, comp_self] at e
  have hk : k = 2 := by omega
  subst k
  refine ⟨comp_tied i i,p,q,fun c => ?_,fun l u => ?_⟩
  · have := c.four
    norm_num [comp_self] at this
  · have h := u.lower.1
    rw [comp_self] at h
    omega

end SpinNorm
end KSFinal
