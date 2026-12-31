import NKKernel

/-! Gradient rows of the previous pole order map to all gradient rows of
the relaxed quotient. The recovered functional kills the latter and is
unique on the true space of top numerators. -/
namespace NodalKoszul
variable {K R V : Type*} [Field K] [CommRing R] [Algebra K R]
  [AddCommGroup V] [Module K V]
variable {E U B Z L G W : Submodule K R}

theorem annihilate {f : W →ₗ[K] R →ₗ[K] V}
    {g : R →ₗ[K] V} (hG : G ≤ B)
    (hf : ∀ w : W, ∀ y ∈ G, f w y = 0)
    (hg : ∀ w : W, ∀ y ∈ B, g ((w:R) * y) = f w y) :
    W * G ≤ g.ker := by
  apply Submodule.mul_le.mpr
  intro w hw y hy
  exact LinearMap.mem_ker.mpr ((hg ⟨w,hw⟩ y (hG hy)).trans (hf ⟨w,hw⟩ y hy))

theorem unique_rows {f : W →ₗ[K] R →ₗ[K] V}
    {g g' : ↥(W * B) →ₗ[K] V}
    (hg : ∀ w : W, ∀ b : B, g (row w b) = f w b)
    (hg' : ∀ w : W, ∀ b : B, g' (row w b) = f w b) :
    g = g' := by
  apply LinearMap.ext
  rintro ⟨x,hx⟩
  change g ⟨x,hx⟩ = g' ⟨x,hx⟩
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem w hw b hb =>
    exact (hg ⟨w,hw⟩ ⟨b,hb⟩).trans (hg' ⟨w,hw⟩ ⟨b,hb⟩).symm
  | add x hx y hy ihx ihy =>
    exact (map_add g ⟨x,hx⟩ ⟨y,hy⟩).trans
      ((congrArg₂ (· + ·) ihx ihy).trans (map_add g' ⟨x,hx⟩ ⟨y,hy⟩).symm)

theorem solve (inside : U * L ≤ Z) (dom : (E * U) * Z ≤ B)
    (high : ExactRows U B (E * (U * L)))
    (low : ExactRows E (U * B) (U * (U * Z))) (hG : G ≤ B)
    (f : ↥(E * U) →ₗ[K] R →ₗ[K] V) (h : Symmetric (E * U) Z f)
    (hf : ∀ w : ↥(E * U), ∀ y ∈ G, f w y = 0) :
    ∃! g : ↥((E * U) * B) →ₗ[K] V,
      (∀ w : ↥(E * U), ∀ b : B, g (row w b) = f w b) ∧
      (∀ v : ↥((E * U) * B), (v:R) ∈ (E * U) * G → g v = 0) := by
  obtain ⟨l,hl⟩ := descends_of_exact (exact_transfer inside dom high low) f h
  let g := l.comp ((E * U) * B).subtype
  have hg : ∀ w : ↥(E * U), ∀ b : B, g (row w b) = f w b :=
    fun w b ↦ hl w b b.2
  refine ⟨g,⟨hg,?_⟩,?_⟩
  · intro v hv
    exact LinearMap.mem_ker.mp (annihilate hG hf hl hv)
  · intro g' hg'
    exact unique_rows hg'.1 hg

end NodalKoszul