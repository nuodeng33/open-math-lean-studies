import IncidenceFlagResolution
import Mathlib.Data.Finset.Basic

/-! Tangential restrictions of one form coefficient in a trivialized kernel bundle. -/
namespace IncidenceFlag
variable {ι K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem correction (P : ι → Module.End K V)
    (idemp : ∀ i v, P i (P i v) = P i v) (comm : ∀ i j v, P i (P j v) = P j (P i v))
    (G : V →ₗ[K] W) (stable : ∀ i u, G u = 0 → G (P i u) = 0)
    (x : ι → V) (zero : ∀ i, G (x i) = 0) (fixed : ∀ i, P i (x i) = x i)
    (agree : ∀ i j, P i (x j) = P j (x i)) (s : Finset ι) :
    ∃ v, G v = 0 ∧ ∀ i ∈ s, P i v = x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, map_zero G, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨v, hv, hi⟩ := ih
    refine ⟨v + (x i - P i v), ?_, ?_⟩
    · rw [map_add, map_sub, hv, zero, stable _ _ hv, sub_zero, add_zero]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [map_add, map_sub, idemp, fixed]
      abel
    · rw [map_add, map_sub, agree j i, comm j i, hi j hj, sub_self, add_zero]

theorem lift [Fintype ι] (P : ι → Module.End K V)
    (idemp : ∀ i v, P i (P i v) = P i v) (comm : ∀ i j v, P i (P j v) = P j (P i v))
    (G : V →ₗ[K] W) (stable : ∀ i u, G u = 0 → G (P i u) = 0)
    (x : ι → V) (w : V) (matchG : ∀ i, G (P i w) = G (x i))
    (fixed : ∀ i, P i (x i) = x i)
    (agree : ∀ i j, P i (x j) = P j (x i)) :
    ∃ v, G v = G w ∧ ∀ i, P i v = x i := by
  obtain ⟨u,hu,he⟩ := correction P idemp comm G stable (fun i => x i - P i w)
    (fun i => by simp only [map_sub, matchG, sub_self])
    (fun i => by simp only [map_sub, fixed, idemp])
    (fun i j => by simp only [map_sub]; rw [agree i j, comm i j]) Finset.univ
  refine ⟨w + u, by rw [map_add, hu, add_zero], ?_⟩
  intro i
  rw [map_add, he i (Finset.mem_univ _)]
  abel

end IncidenceFlag
