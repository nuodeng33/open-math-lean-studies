import JetLengthOperators

namespace JetLength

open Finset
variable {K B I J : Type} [Field K] [DecidableEq I]

theorem row_blend (v : J → B → I → K) (j : J) (g : Faces B I K) :
    blend (row v [j]) g = step (v j) g := by
  ext b S
  rw [← singleton_layer _ _ _ (row_single v j)]
  apply Eq.symm
  apply sum_subset
  · exact fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  intro T ht hn
  have hne : T.card ≠ 1 := fun he => hn (mem_powersetCard.mpr ⟨mem_powerset.mp ht,he⟩)
  rw [row_pure v [j] b T hne,zero_mul]

theorem row_append (v : J → B → I → K) (s t : List J) :
    blend (row v s) (row v t) = row v (s++t) := by
  induction s with
  | nil => exact vacuum_blend _
  | cons j s ih =>
    have e (w : List J) : row v (j::w) = blend (row v [j]) (row v w) :=
      (row_blend v j _).symm
    rw [List.cons_append, e s, e (s ++ t), blend_three, ih]

theorem row_mem (v : J → B → I → K) (s : List J) : row v s ∈ profile v :=
  Submodule.subset_span ⟨s, rfl⟩

theorem closed_row {v : J → B → I → K} {f : Faces B I K} (hf : f ∈ profile v)
    (s : List J) : blend (row v s) f ∈ profile v := by
  induction hf using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨t,rfl⟩ := ha
    rw [row_append]
    exact row_mem _ _
  | zero => rw [blend_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h g => rw [blend_add]; exact Submodule.add_mem _ h g
  | smul a _ _ h => rw [blend_scal]; exact Submodule.smul_mem _ a h

theorem closed_blend {v : J → B → I → K} {f g : Faces B I K} (hf : f ∈ profile v)
    (hg : g ∈ profile v) : blend f g ∈ profile v := by
  induction hg using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s,rfl⟩ := ha
    rw [blend_swap]
    exact closed_row hf s
  | zero => rw [blend_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h g => rw [blend_add]; exact Submodule.add_mem _ h g
  | smul a _ _ h => rw [blend_scal]; exact Submodule.smul_mem _ a h

end JetLength
