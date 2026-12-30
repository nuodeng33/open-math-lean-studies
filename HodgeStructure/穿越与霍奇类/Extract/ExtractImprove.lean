import ExtractTest

open Module
open scoped Classical
noncomputable section
namespace Extract

variable {K T V : Type*} [Field K] [AddCommGroup T] [Module K T]
  [AddCommGroup V] [Module K V]

variable {f : T →ₗ[K] V} {y : V} {d : ℕ} {z : Dual K V → Fin d → T}


theorem inside (h : formula f y d z) : y ∈ LinearMap.range f := by
  by_contra hy
  obtain ⟨w,hw,hz⟩ := separator hy
  obtain ⟨i,hi⟩ := detect h hw
  exact hi (hz _ ⟨z w i,rfl⟩)

theorem expand (h : formula f y d z)
    {U : Submodule K V} {w : Dual K V}
    (hw : w y ≠ 0) (hz : ∀ v ∈ U, w v = 0) :
    ∃ i : Fin d, U < U ⊔ Submodule.span K {f (z w i)} := by
  obtain ⟨i,hi⟩ := detect h hw
  refine ⟨i, lt_of_le_not_ge le_sup_left ?_⟩
  intro hu
  have k : Submodule.span K {f (z w i)} ≤ U := le_sup_right.trans hu
  exact hi (hz _ (k (Submodule.subset_span (Set.mem_singleton _))))

theorem step (h : formula f y d z) {U : Submodule K V} (hy : y ∉ U) :
    ∃ w : Dual K V, w y ≠ 0 ∧ (∀ v ∈ U, w v = 0) ∧
       ∃ i : Fin d, U < U ⊔ Submodule.span K {f (z w i)} := by
  obtain ⟨w,hw,hz⟩ := separator hy
  exact ⟨w,hw,hz,expand h hw hz⟩

end Extract
end
