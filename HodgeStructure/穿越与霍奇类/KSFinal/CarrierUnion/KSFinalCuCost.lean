import KSFinalCuRows

namespace KSFinal
namespace CarrierUnion

open Finset

variable {I T J : Type*} {P : J → Type*}
    [Fintype J] [DecidableEq I] [∀ j, Fintype (P j)]

def cost (color : ∀ j, P j → I) (z : ∀ j, P j → ℤ) (i : I) : ℕ :=
  ∑ j, ∑ s, if color j s = i then (z j s).natAbs else 0

def value (d z : ∀ j, P j → ℤ) : ℤ :=
  ∑ j, ∑ s, z j s * d j s

def demand (color : ∀ j, P j → I) (j : J) (i : I) : ℕ :=
  ∑ s, if color j s = i then 1 else 0

def Feasible (color : ∀ j, P j → I) (d : ∀ j, P j → ℤ)
    (m : ℤ) (b : I → ℕ) : Prop :=
  ∃ z : ∀ j, P j → ℤ, cost color z ≤ b ∧ value d z = m

theorem cost_le (color : ∀ j, P j → I) (z : ∀ j, P j → ℤ) (j : J)
    (p : ∀ s, z j s ≠ 0) : demand color j ≤ cost color z := by
  intro i
  unfold demand cost
  refine le_trans ?_ (single_le_sum (s := univ)
    (f := fun k => ∑ s, if color k s = i then (z k s).natAbs else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ j))
  apply sum_le_sum
  intro s _
  split
  · exact Int.natAbs_pos.mpr (p s)
  exact le_rfl

section
variable [DecidableEq J]

def buy (P : J → Type*) (k : J) : ∀ j, P j → ℤ :=
  fun j _ => if j = k then 1 else 0

theorem cost_buy (color : ∀ j, P j → I) (k : J) :
    cost color (buy P k) = demand color k := by
  funext i
  unfold cost
  rw [sum_eq_single k]
  · simp [demand,buy]
  · intro j _ e
    simp [buy,e]
  simp

theorem value_buy (d : ∀ j, P j → ℤ) (k : J) :
    value d (buy P k) = ∑ s, d k s := by
  unfold value
  rw [sum_eq_single k]
  · simp [buy]
  · intro j _ e
    simp [buy,e]
  simp

variable [Fintype T] [∀ j, Nonempty (P j)]

theorem menu (a : Tags (Grid T P)) (task : J → T) (color : ∀ j, P j → I)
    (t : T) (b : I → ℕ) :
    Feasible color (a.key task) (a.target t) b ↔
      ∃ j, task j = t ∧ demand color j ≤ b := by
  constructor
  · rintro ⟨z,c,h⟩
    obtain ⟨j,e,p⟩ := a.full_row task t z h
    exact ⟨j,e,(cost_le _ _ j p).trans c⟩
  rintro ⟨j,rfl,e⟩
  exact ⟨buy P j,by rwa [cost_buy],by rw [value_buy,a.total]⟩

end

end CarrierUnion
end KSFinal
