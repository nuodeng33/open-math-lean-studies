module

public import LogRank.RiverLift

/-! Weight a correlation tail by the original factor, preserving the sign amplitude in the main term. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.River

open Finset Real
open scoped Classical
open Matrix Moment Angle Compression Equinox
variable {X Y H J Z W : Type} [Fintype H] [Fintype J] [Fintype Z] [Fintype W]
  {f : X → Y → Bool} {U : Finset X} {T : Finset Y}
  {x : X → H → ℝ} {y : Y → H → ℝ} {L c a b ε η : ℝ}
  {m n k r : ℕ}


theorem cost_one {i : X} {z : X → J → ℝ}
    (h : Aligned f U T x y)
    (hx : ∀ j ∈ U, en (x j) ≤ 2)
    (hz : Grove.SeparatedTail U z η ((U.card:ℝ)*ε)) (hi : i ∈ U) (m : ℕ) :
    Moment.avg U (fun j => (lifted x z m i ⬝ᵥ lifted x z m j)^2) ≤
        (η^2)^m * ((Equinox.norm f U T)⁻¹)^2 + 4*ε := by
  let g := fun j => if η < |z j ⬝ᵥ z i| then (4:ℝ) else 0
  have hu : Moment.avg U g ≤ 4*ε := by
    rw [Moment.avg,div_le_iff₀ (card_real h.row)]
    unfold g
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    linarith only [hz.2 i hi]
  have he : Moment.avg U (fun j => (lifted x z m i ⬝ᵥ lifted x z m j)^2) ≤
      Moment.avg U (fun j => (η^2)^m * (x j ⬝ᵥ x i)^2 + g j) := by
    apply avg_mono
    intro j hj
    rw [dotProduct_comm]
    exact split_one (η := η) (hx i hi) (hx j hj) (hz.1 i hi) (hz.1 j hj) m
  rw [avg_add,avg_mul,h.purity i hi] at he
  exact he.trans (add_le_add le_rfl hu)

theorem cost {z : X → J → ℝ}
    (h : Aligned f U T x y) (hp : Peak f L U T) (hl : 2 ≤ L)
    (hz : Grove.SeparatedTail U z η ((U.card:ℝ)*ε)) (m : ℕ) :
    weight U (lifted x z m) ≤ (η^2)^m * ((Equinox.norm f U T)⁻¹)^2 + 4*ε := by
  have he : 1+2/L ≤ 2 := by linarith only [div_le_one_of_le₀ hl hp.pos.le]
  exact avg_le h.row (fun i hi =>
    cost_one h (fun j hj => (h.left_cap hp j hj).trans he) hz hi m)

end LogRank.River
