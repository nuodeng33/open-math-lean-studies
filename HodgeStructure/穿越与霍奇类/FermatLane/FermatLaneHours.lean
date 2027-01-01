import FermatLaneGenerate

namespace FermatLane

variable {A : Type*} [AddCommGroup A]

theorem free_value (c : Fin 20 → ℤ) :
    free c = ∑ i : Fin 20, c i • unit (col i) := by
  simp [free, LinearMap.sum_apply]

theorem free_one (i : Fin 20) : free (Pi.single i 1) = unit (col i) := by
  rw [free_value, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem in_base {v : Word} (h : Rule v) : v ∈ base :=
  Submodule.subset_span (show v ∈ {x : Word | Rule x} from h)

theorem vanishes (S : Submodule ℤ Word) (h : base ≤ S) :
    Laws (fun i => S.mkQ (unit i)) := by
  rw [← base_eq, Submodule.ker_mkQ]
  exact h

theorem seed_twice : seed + seed ∈ base := by
  have e := twice_seed (vanishes base le_rfl)
  rw [← seed_eval, ← map_add] at e
  exact (Submodule.Quotient.mk_eq_zero base).mp e

theorem one_step (i : ℕ) (hi : i < 110) : unit i ∈ big := by
  apply (Submodule.Quotient.mk_eq_zero big).mp
  have a : base ≤ big := le_sup_left.trans (show enlarged ≤ big from le_sup_left)
  apply determine (vanishes big a) _ _ i hi
  · rw [← seed_eval]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((show enlarged ≤ big from le_sup_left)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self seed)))
  · intro j
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact Submodule.mem_sup_right ⟨_, free_one j⟩

end FermatLane
