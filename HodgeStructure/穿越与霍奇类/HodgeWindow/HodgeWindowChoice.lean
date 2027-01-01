import HodgeWindowStable

namespace HodgeWindow

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {I : Type*}

variable (D : Operators K V I) (F : Submodule K V)

open Module
variable [FiniteDimensional K V]

theorem fixed_mem (x : V) : x ∈ fixed D F ↔ ∀ is : List I, transport D is x ∈ F :=
  ⟨fun h => all_words D F h, fun h => (optimal_test D F x).mpr (fun is _ => h is)⟩

omit [FiniteDimensional K V] in
theorem repeat_word (E : Operators K V Unit) (x : V) (is : List Unit) :
    transport E is x = (E.pull ())^[is.length] x := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    cases i
    rw [transport, ih, List.length_cons, Function.iterate_succ_apply]

theorem one_test (E : Operators K V Unit) (same : fixed D F = fixed E F) (x : V) :
    (∀ is : List I, transport D is x ∈ F) ↔
    ∀ j ≤ loss D F, (E.pull ())^[j] x ∈ F := by
  have eq : loss D F = loss E F := by unfold loss; rw [same]
  rw [← fixed_mem, same, optimal_test, eq]
  constructor
  · intro h j hj
    have a := h (List.replicate j ()) (by simpa)
    simpa only [repeat_word, List.length_replicate] using a
  · intro h is hi
    rw [repeat_word]
    exact h _ hi

omit [FiniteDimensional K V] in
theorem stable_transfer {J : Type*} (E : Operators K V J)
    (h : ∀ j, ∀ x ∈ fixed D F, E.pull j x ∈ fixed D F) :
    fixed D F ≤ fixed E F := maximal E F (substart D F _) h

end HodgeWindow
