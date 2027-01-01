import HodgeWindowChoice

namespace HodgeWindow

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {I : Type*}

variable (D : Operators K V I) (F : Submodule K V)

open Module
variable [FiniteDimensional K V]

theorem cert (E : Operators K V Unit)
    (stable : ∀ x ∈ fixed D F, E.pull () x ∈ fixed D F)
    (small : finrank K (chain E F (loss D F)) ≤ finrank K (fixed D F)) :
    fixed D F = fixed E F := by
  have le : fixed D F ≤ fixed E F := stable_transfer D F E (fun _ => stable)
  exact Submodule.eq_of_le_of_finrank_le le
    ((Submodule.finrank_mono (retain E F _)).trans small)

theorem test_by_size (E : Operators K V Unit)
    (stable : ∀ x ∈ fixed D F, E.pull () x ∈ fixed D F)
    (small : finrank K (chain E F (loss D F)) ≤ finrank K (fixed D F)) (x : V) :
    (∀ is : List I, transport D is x ∈ F) ↔
    ∀ j ≤ loss D F, (E.pull ())^[j] x ∈ F :=
  one_test D F E (cert D F E stable small) x

theorem by_sum (E : Operators K V Unit) (s : Finset I) (c : I → K)
    (combine : ∀ x, E.pull () x = ∑ i ∈ s, c i • D.pull i x)
    (small : finrank K (chain E F (loss D F)) ≤ finrank K (fixed D F)) (x : V) :
    (∀ is : List I, transport D is x ∈ F) ↔
    ∀ j ≤ loss D F, (E.pull ())^[j] x ∈ F := by
  have h : ∀ y ∈ fixed D F, E.pull () y ∈ fixed D F := by
    intro y hy
    rw [combine y]
    apply Submodule.sum_mem
    intro i _
    exact (fixed D F).smul_mem (c i) (fixed_step D F hy i)
  exact test_by_size D F E h small x

end HodgeWindow
