import HodgeWindowBudget

namespace HodgeWindow

variable {K : Type*} [Field K] {I : Type*} [Fintype I]
  {B : Type*} (q : B → ℕ)

theorem isolate [DecidableEq I] (s : Slot q) (z : Slot q → I → K)
    (zero : z s = 0) (one : quadratic q z s = 1)
    (all : ∀ i, ∃ t, z t = coord i) : Function.Injective (rows q z) := by
  intro x y h
  have he (t : Slot q) : pairing (z t) x.2 + x.1 * quadratic q z t =
      pairing (z t) y.2 + y.1 * quadratic q z t := congrFun h t
  have h0 : x.1 = y.1 := by simpa [zero, one, pairing] using he s
  refine Prod.ext h0 ?_
  ext i
  obtain ⟨t,ht⟩ := all i
  simpa only [ht, coord_eval, h0, add_left_inj] using he t

theorem fill_slots [Nonempty I] [Fintype B] (b : B) (depth : 2 ≤ q b)
    (count : Fintype.card I + 1 ≤ ∑ j, q j) :
    ∃ z : Slot q → I → K, Function.Injective (rows q z) := by
  classical
  let s : Slot q := ⟨b, 1, depth⟩
  let t : Slot q := ⟨b, 0, by omega⟩
  obtain ⟨u, hu⟩ := reserve q s count
  let z : Slot q → I → K := fun i => if i = s then 0 else coord (u i)
  have ht : t ≠ s := by simp [t,s]
  have he : z t = coord (u t) := ite_eq_right ht
  refine ⟨z, isolate q s z (ite_eq_left rfl) ?_ ?_⟩
  · change quadratic q z ⟨b,1,depth⟩ = 1
    rw [second_slot]
    change pairing (z t) (z t) = 1
    rw [he, coord_sq]
  · intro i
    obtain ⟨a,ha⟩ := hu i
    exact ⟨a, by rw [← ha]; exact ite_eq_right a.property⟩

end HodgeWindow
