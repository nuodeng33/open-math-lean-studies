import JetMonomial
import Mathlib.Data.Fintype.BigOperators

/-! Produce polynomial quadratic coefficients. -/
namespace SecondJet
open Matrix
open scoped Pointwise

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S]

omit [DecidableEq ι] in
theorem asQuadratic (h : ι → S) (F : S) (hsq : F ∈ (Ideal.span (Set.range h)) ^ 2) :
    ∃ A : Matrix ι ι S, F = ∑ i, ∑ j, A i j * (h i * h j) := by
  have hr : Set.range h * Set.range h =
      Set.range (fun p : ι × ι ↦ h p.1 * h p.2) := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := Set.mem_mul.mp hx
      exact ⟨(i,j), rfl⟩
    · rintro ⟨⟨i,j⟩, rfl⟩
      exact Set.mem_mul.mpr ⟨h i, ⟨i, rfl⟩, h j, ⟨j, rfl⟩, rfl⟩
  rw [pow_two, Ideal.span_mul_span, hr] at hsq
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hsq
  rw [Fintype.sum_prod_type] at hc
  exact ⟨Matrix.of fun i j ↦ c (i,j), hc.symm⟩

/-- Projection to the homogeneous part of degree d. The other operators
return the corresponding homogeneous coefficient after a degree-k factor. -/
structure DegreePart (S : Type*) [CommRing S] (d : ℕ) (hom : ℕ → S → Prop) where
  ε : S →+* S
  unit : ∀ b, ε b = b → b ≠ 0 → IsUnit b
  keep : S →+ S
  cut : ℕ → S → S
  stays : ∀ F, hom d F → keep F = F
  factors : ∀ k z U, hom k z → keep (U * z) = cut k U * z
  zero : ∀ k, d < k → ∀ U, cut k U = 0
  const : ∀ U, ε (cut d U) = cut d U
  degrees : ∀ k U, hom (d-k) (cut k U)

variable {R K : Type*} [CommRing R] [Field K] [Algebra K S] [Algebra K R]
  {d s : ℕ} {t : TraceData K S R d s}

namespace JetInput

variable (u : JetInput t ι)

theorem homogeneousCoefficients (p : DegreePart S d t.hom)
    (hF : t.hom d u.F)
    (hsq : u.F ∈ (Ideal.span (Set.range u.h)) ^ 2) :
    ∃ A : Matrix ι ι S, (u.F = ∑ i, ∑ j, A i j * (u.h i * u.h j)) ∧
      (∀ i j, d < u.e i + u.e j → A i j = 0) ∧
      (∀ i j, u.e i + u.e j = d → p.ε (A i j) = A i j) ∧
      (∀ i j, t.hom (d - (u.e i + u.e j)) (A i j)) := by
  obtain ⟨Q, hQ⟩ := asQuadratic _ _ hsq
  refine ⟨Matrix.of (fun i j ↦ p.cut (u.e i + u.e j) (Q i j)), ?_, ?_, ?_, ?_⟩
  · calc
      u.F = p.keep u.F := (p.stays _ hF).symm
      _ = _ := by
        rw [hQ]
        simp only [map_sum, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        exact p.factors _ _ _ (t.mul _ _ _ _ (u.homog i) (u.homog j))
  · exact fun _ _ hl ↦ p.zero _ hl _
  · intro i j he
    simp only [Matrix.of_apply, he, p.const]
  · exact fun i j ↦ p.degrees _ _

end JetInput
end SecondJet
