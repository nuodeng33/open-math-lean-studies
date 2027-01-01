import PowerSlotsTable

namespace PowerSlots

variable {I J K : Type} [Field K] [DecidableEq I]

abbrev Box (I J K : Type) := (I → K) × (J → K)

def ray (i : I) (j : J) (c : K) (y : J → K) : I → K :=
  Pi.single i (c * y j)

def Keeps (T : Box I J K →ₗ[K] Box I J K)
    (A B : (J → K) → I → K) : Prop :=
  ∀ y, (T (A y,y)).1 = B (T (A y,y)).2

theorem unit_value (i : I) (j : J) (c : K) (y : J → K) :
    ray i j c y i = c * y j := by
  simp [ray]

theorem sum_units [Fintype I] (x : I → K) :
    ∑ i, Pi.single i (x i) = x := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

omit [DecidableEq I] in
theorem keeps_split (T : Box I J K →ₗ[K] Box I J K)
    (h : Keeps T 0 0) (x : I → K) (y : J → K) :
    (T (x,y)).1 = (T (x,0)).1 ∧
    (T (x,y)).2 = (T (x,0)).2 + (T (0,y)).2 := by
  have hz : (T (0,y)).1 = 0 := h y
  have hadd : T (x,y) = T (x,0) + T (0,y) := by
    rw [← map_add]
    simp
  rw [hadd]
  simp [hz]

end PowerSlots
