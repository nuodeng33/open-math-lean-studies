import ExtractImprove

open Module
open scoped Classical
noncomputable section
namespace Extract

variable {K T V : Type*} [Field K] [AddCommGroup T] [Module K T]
  [AddCommGroup V] [Module K V]


inductive Path (f : T →ₗ[K] V) (y : V) {d : ℕ} (z : Dual K V → Fin d → T) :
    Submodule K V → List T → Prop where
  | done {U} (mem : y ∈ U) : Path f y z U []
  | next {U} {w : Dual K V} {i : Fin d} {l}
      (found : w y ≠ 0) (old : ∀ v ∈ U, w v = 0)
      (rise : U < U ⊔ Submodule.span K {f (z w i)})
      (tail : Path f y z (U ⊔ Submodule.span K {f (z w i)}) l) :
      Path f y z U (z w i :: l)

variable {f : T →ₗ[K] V} {y : V} {d : ℕ} {z : Dual K V → Fin d → T}

variable [FiniteDimensional K V]

theorem reach (h : formula f y d z) (n : ℕ) (U : Submodule K V)
    (budget : finrank K V ≤ finrank K U + n) :
    ∃ l : List T, Path f y z U l ∧ l.length ≤ n := by
  induction n generalizing U with
  | zero =>
    have eq : U = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm U.finrank_le (by omega))
    refine ⟨[],.done ?_,le_rfl⟩
    rw [eq]
    exact Submodule.mem_top
  | succ n ih =>
    by_cases hy : y ∈ U
    · exact ⟨[],.done hy,Nat.zero_le _⟩
    obtain ⟨w,fw,ow,i,hi⟩ := step h hy
    have a := Submodule.finrank_lt_finrank_of_lt hi
    obtain ⟨l,lp,lb⟩ := ih (U ⊔ Submodule.span K {f (z w i)}) (by omega)
    exact ⟨_, .next fw ow hi lp, Nat.succ_le_succ lb⟩

end Extract
end
