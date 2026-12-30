import KSFinalCuCost
import Mathlib.Data.Fintype.BigOperators

namespace KSFinal
namespace CarrierUnion

open Finset

variable {I J T : Type*}

abbrev Slots (v : J → I → ℕ) (j : J) := Σ i, Fin (v j i)
def paint (v : J → I → ℕ) : ∀ j, Slots v j → I := fun _ a => a.1

theorem nonempty_slots (v : J → I → ℕ) (nz : ∀ j, v j ≠ 0) (j : J) :
    Nonempty (Slots v j) := by
  by_contra empty
  apply nz j
  funext i
  by_contra n
  exact empty ⟨⟨i,0,Nat.pos_of_ne_zero n⟩⟩

section
variable [Fintype I] [DecidableEq I]

theorem count_slots (v : J → I → ℕ) (j : J) :
    demand (paint v) j = v j := by
  funext i
  unfold demand paint
  rw [Fintype.sum_sigma,sum_eq_single i]
  · simp
  · intro j _ e
    simp [e]
  simp

variable [Fintype J] [DecidableEq J] [Fintype T]

omit [Fintype I] [DecidableEq J] in
theorem scale (P : J → Type*) [∀ j, Fintype (P j)] (c : ∀ j, P j → I)
    (d : ∀ j, P j → ℤ) (m : ℤ) (b : I → ℕ) :
    Feasible c (fun j s => 4*d j s) (4*m) b ↔ Feasible c d m b := by
  have e (z : ∀ j, P j → ℤ) :
      value (fun j s => 4*d j s) z = 4*value d z := by
    unfold value
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    rw [mul_left_comm]
  unfold Feasible
  simp_rw [e,mul_right_inj' (show (4:ℤ) ≠ 0 by decide)]

theorem encode (v : J → I → ℕ) (nz : ∀ j, v j ≠ 0) (task : J → T) :
    ∃ (d : ∀ j, Slots v j → ℤ) (m : T → ℤ),
      (∀ j s, 4 ≤ d j s ∧ 4 ∣ d j s) ∧
      (∀ t, 4 ≤ m t ∧ 4 ∣ m t) ∧ Function.Injective m ∧
      ∀ t b, Feasible (paint v) d (m t) b ↔ ∃ j, task j = t ∧ v j ≤ b := by
  let _ := nonempty_slots v nz
  let a := canonical (Grid T (Slots v))
  refine ⟨fun j s => 4*a.key task j s,fun t => 4*a.target t,?_,?_,?_,?_⟩
  · intro j s
    have := a.key_pos task j s
    exact ⟨by dsimp; omega,dvd_mul_right _ _⟩
  · intro t
    have := a.target_pos t
    exact ⟨by dsimp; omega,dvd_mul_right _ _⟩
  · intro x y h
    apply a.distinct
    exact mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide) h
  intro t b
  rw [scale,menu]
  simp_rw [count_slots]

end

end CarrierUnion
end KSFinal
