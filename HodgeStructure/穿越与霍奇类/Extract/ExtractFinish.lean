import ExtractRun

open Module
open scoped Classical
noncomputable section
namespace Extract

variable {K T V : Type*} [Field K] [AddCommGroup T] [Module K T]
  [AddCommGroup V] [Module K V]

variable {f : T →ₗ[K] V} {y : V} {d : ℕ} {z : Dual K V → Fin d → T}


theorem certifies {U : Submodule K V} {l : List T} (p : Path f y z U l)
    (B : Submodule K V) (s : U ≤ B) (q : ∀ a ∈ l, f a ∈ B) : y ∈ B := by
  induction p with
  | done h => exact s h
  | next h g k p ih =>
    refine ih (sup_le s (Submodule.span_le.mpr ?_)) ?_
    · rintro a ⟨⟩
      exact q _ (List.mem_cons_self ..)
    · exact fun a ha => q a (List.mem_cons_of_mem _ ha)

theorem take_out {l : List T} (p : Path f y z ⊥ l) :
    ∃ a ∈ Submodule.span K {b | b ∈ l}, f a = y := by
  let S := Submodule.span K {b | b ∈ l}
  have hy : y ∈ S.map f := by
    apply certifies p _ bot_le
    intro a ha
    exact ⟨a,Submodule.subset_span ha,rfl⟩
  exact hy

theorem finite_return [FiniteDimensional K V] (h : formula f y d z) :
    ∃ l : List T, Path f y z ⊥ l ∧ l.length ≤ finrank K V ∧
      ∃ a ∈ Submodule.span K {b | b ∈ l}, f a = y := by
  obtain ⟨l,p,b⟩ := reach h (finrank K V) ⊥ (by simp)
  exact ⟨l,p,b,take_out p⟩

end Extract
end
