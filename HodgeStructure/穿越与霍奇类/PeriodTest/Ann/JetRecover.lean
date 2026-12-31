import JetConormal

/-! From the three homogeneous period probes to a polynomial quadratic form
whose symmetrization is invertible over the entire polynomial ring. -/
namespace SecondJet
open Matrix

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S]

theorem constantSym (d : ℕ) (e : ι → ℕ) (bd : ∀ i, e i < d)
    (sum : (∑ _ : ι, d) = (∑ i, e i) + ∑ i, e i)
    (ε : S →+* S) (A : Matrix ι ι S)
    (zero : ∀ i j, d < e i + e j → A i j = 0)
    (fix : ∀ i j, e i + e j = d → ε (A i j) = A i j) :
    ε (A + Aᵀ).det = (A + Aᵀ).det := by
  let f := fun i ↦ d - e i
  have h : (∑ i, f i) + ∑ i, e i = ∑ _ : ι, d := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (bd i).le
  have hsum : (∑ _ : ι, d) = (∑ i, f i) + ∑ i, f i := by omega
  apply fixedDet d f hsum ε
  · intro i j hi
    dsimp [f] at hi
    have := bd i
    have := bd j
    simp [zero i j (by omega), zero j i (by omega)]
  · intro i j he
    dsimp [f] at he
    have := bd i
    have := bd j
    rw [Matrix.add_apply, Matrix.transpose_apply, map_add, fix i j (by omega), fix j i (by omega)]

variable {R K : Type*} [CommRing R] [Field K] [Algebra K S] [Algebra K R]
  {d s : ℕ} {t : TraceData K S R d s}

namespace JetInput

variable (u : JetInput t ι)

theorem recover (p : DegreePart S d t.hom)
    (one : t.hom 0 1) (dd : 2 ≤ d) (range : d + (d-2) ≤ s)
    (gen : Algebra.adjoin K {a : S | t.hom 1 a} = ⊤)
    (ker : ∀ a, t.π a = 0 → a ∈ Ideal.span (Set.range u.h))
    (hF : t.hom d u.F)
    (syz : ∀ r : ι → S, (∑ j, r j * u.h j) = 0 → ∀ j, t.π (r j) = 0)
    (polar : (Matrix.of fun i j ↦ t.π (u.c i j)).det ≠ 0)
    (van : Passes t) :
    ∃ A : Matrix ι ι S, (u.F = ∑ i, ∑ j, A i j * (u.h i * u.h j)) ∧
      (∀ i j, d < u.e i + u.e j → A i j = 0) ∧
      (∀ i j, t.hom (d - (u.e i + u.e j)) (A i j)) ∧
      IsUnit (A + Aᵀ) := by
  have hsq := u.fromPeriods one dd range gen ker van
  obtain ⟨A, form, z, f, hom⟩ := u.homogeneousCoefficients p hF hsq
  refine ⟨A, form, z, hom, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  exact p.unit _ (constantSym d u.e u.bd u.sum p.ε A z f) (u.nonzeroSym syz polar A form)

end JetInput
end SecondJet
