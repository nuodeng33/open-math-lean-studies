import MiddleReturnRows

namespace MiddleReturn

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]

variable {I : Type*} {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

theorem test_all [FiniteDimensional K V] {A : Module.End K V}
    (f : ∀ i, V →ₗ[K] W i) (B : ∀ i, Module.End K (W i))
    (weight : I → K)
    (hall : ∀ i, Model (B i)) (hw : ∀ i, weight i ≠ 0)
    (sees : ∀ x, (∀ i, f i x = 0) → x = 0)
    (reads : ∀ i x, f i (A x) = weight i • B i (f i x)) :
    IsUnit A := by
  apply unit_ker
  intro x hx
  apply sees
  intro i
  apply tested (hall i)
  exact scalar_ker _ (hw i) (by rw [← reads, hx, map_zero])

open Filter

theorem test_large [CharZero K] [FiniteDimensional K V] {A : Module.End K V}
    (f : ∀ i, V →ₗ[K] W i) (B : ∀ i, Module.End K (W i))
    (weight : I → K)
    (hall : ∀ i, Model (B i)) (hw : ∀ i, weight i ≠ 0)
    (sees : ∀ x, (∀ i, f i x = 0) → x = 0)
    (reads : ∀ i x, f i (A x) = weight i • B i (f i x))
    {c : ℕ} (hc : c ≠ 0) (D : Module.End K V) :
    ∀ᶠ t : ℕ in atTop, IsUnit (A + (t : K)^c • D) :=
  pencil_large hc (test_all f B weight hall hw sees reads) D

end MiddleReturn
