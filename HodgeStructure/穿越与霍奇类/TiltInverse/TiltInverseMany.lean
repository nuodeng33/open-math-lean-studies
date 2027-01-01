import TiltInverseOne

namespace TiltInverse

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {E C G : Module.End ℚ V} {v : ℕ → V} {n : ℕ}
variable {S T : Module.End ℚ V} {A : Subalgebra ℚ (Module.End ℚ V)}

theorem interpolate {ι : Type*} (x : ι → V) (t : T ∈ A)
    (h : ∀ i, ∃ c : ℚ, c ≠ 0 ∧ T (x i) = c • (x i)) (s : Finset ι) :
    ∃ S ∈ A, ∀ i ∈ s, S (T (x i)) = x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,A.zero_mem,fun i hi => False.elim (Finset.notMem_empty i hi)⟩
  | @insert i s _ ih =>
    obtain ⟨S,hS,hs⟩ := ih
    obtain ⟨a,ha,he⟩ := h i
    refine ⟨improve S T a, improve_mem hS t a, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · exact add_new S he ha
    obtain ⟨b,_,hb⟩ := h j
    exact keep hb (hs j hj') a

end TiltInverse
