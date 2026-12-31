import PoleLiftWeight

namespace PoleLift

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

variable (T : Window A B C)
variable {I L D : Type*} [AddCommGroup L] [AddCommGroup D]

/-- A family of coordinate probes. The target group D represents the
top local cohomology after reducing the chosen gradient directions. -/
structure Probe (T : Window A B C) (I L D : Type*)
    [AddCommGroup L] [AddCommGroup D] where
  read : I → C →+ D
  factor : I → L →+ D
  lifts : L →+ C
  kills : ∀ i z, read i (T.v z) = 0
  raw : ∀ i x, read i (lifts x) = factor i x
  separate : ∀ x, (∀ i, factor i x = 0) → x = 0

variable {T} (P : Probe T I L D)

theorem probe_zero {t : C} (h : Tail T t) (i : I) : P.read i t = 0 := by
  obtain ⟨z,rfl⟩ := (tail_iff T t).mp h
  exact P.kills i z

theorem single_zero (x : L) (h : Tail T (P.lifts x)) : x = 0 := by
  apply P.separate
  intro i
  rw [← P.raw]
  exact probe_zero P h i

theorem single_eq (x y : L) (h : Tail T (P.lifts x - P.lifts y)) : x = y := by
  apply sub_eq_zero.mp
  exact single_zero P (x-y) (by rw [map_sub]; exact h)

end PoleLift
