import PrismBoundary
import PrismLocal
import PrismMotion
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace Prism
open Module
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder I]
variable (g : I → V ≃ₗ[K] V)
variable [NeZero (2 : K)] [Fintype I] [FiniteDimensional K V]

theorem dimension {l : List I} (hl : l.Pairwise (· < ·)) (hI : ∀ i, i ∈ l) :
    finrank K (chord g) + finrank K (LinearMap.ker (horizon g l)) =
      ∑ i, finrank K (level g i) := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker (obstruction g l)
  rw [LinearMap.range_eq_top.mpr (full_boundary g l),finrank_top,finrank_prod,
      finrank_pi_fintype] at h₁
  have h₂ := LinearMap.finrank_range_add_finrank_ker (output g l)
  rw [output_range g hl hI,← origin_range,LinearMap.finrank_range_of_inj (origin_inj g l)] at h₂
  rw [h₂]
  exact Nat.add_left_cancel (h₁.trans (Nat.add_comm _ _))

theorem finite_linear_data {l : List I} (hl : l.Pairwise (· < ·)) (hI : ∀ i, i ∈ l)
    (h : simpleIn g) (hd : finrank K V ≠ 1) :
    (finrank K (chord g) + finrank K (LinearMap.ker (horizon g l)) =
      ∑ i, finrank K (level g i)) ∧
    stable g (chord g) ∧
    (∀ P : Submodule K (I → V), P ≤ chord g → stable g P → P = ⊥ ∨ P = chord g) ∧
    (∀ i,finrank K (displacement g i).range = finrank K (level g i)) ∧
    (∀ i (v : chord g),displacement g i v = move g i v.val - v.val) ∧
    (∀ i v, v ∈ chord g → (∀ x ∈ level g i, g i x = x) →
      move g i (move g i v) = v) ∧
    (∀ i v, v ∈ chord g → (∀ x ∈ level g i, g i x = -x) →
      move g i (move g i v - v) - (move g i v - v) = 0) ∧
    (∀ i (v : I → V), returnTrip g i v
      (back g i (over g i (v i) 0).1 (over g i (v i) 0).2) = move g i v) ∧
    (∀ v, sweep g v l = -v + jumps g (follow g v 0 l)) ∧
    (∀ x, sweep g (jumps g x) l = jumps g (-(follow g 0 x l))) :=
  ⟨dimension g hl hI, (irreducible g h).1, (irreducible g h).2,
    jump_rank g h hd, displacement_eq g, fun i _ => double_move g i,
    fun i _ => nil_jump g i, braid_value g, sweep_eq g hl hI, infinity_on_jumps g hl hI⟩

end Prism
