import KSFinalMtDual

namespace KSFinal
namespace MomentTrace



variable {K R S B I V U : Type*} [Field K]
variable [CommRing R] [CommRing S] [Algebra K S]
variable [CommRing B] [Algebra K B] [Algebra S B] [IsScalarTower K S B]
variable [FiniteDimensional K B] [Fintype I] [DecidableEq I]

/-- If a quotient of the pairing algebra over the residue field displays
a full set of independent coordinates, these coordinates have lifts giving
a non-vanishing determinant at the higher level. -/
theorem high_minor (q : R →+* S) (t : R) (j : ℕ) (ht : IsNilpotent t)
    (hk : ∀ a : R, q a = 0 → t ^ (j+1) ∣ a)
    (hs : t ^ (j * Fintype.card I) ≠ 0)
    (μ : S →ₗ[K] K) (ℓ : B →ₗ[S] S)
    (hμ : ∀ s, (∀ a, μ (a * s) = 0) → s = 0)
    (hℓ : ∀ y, (∀ x, ℓ (x * y) = 0) → y = 0)
    (p : U → B) (hp : Function.Surjective p) (H : U → U → R)
    (hH : ∀ u v, q (H u v) = ℓ (p u * p v))
    (x : I → B) (φ : I → Module.Dual K B)
    (hφ : ∀ i (a : S) (z : B), φ i (a • z) = μ (a * q (t ^ j)) * φ i z)
    (hd : ∀ i l, φ l (x i) = if i = l then 1 else 0) :
    ∃ f g : I → U, (Matrix.of fun i l => H (f i) (g l)).det ≠ 0 := by
  choose y hy using fun l => lift_coordinate μ ℓ hμ hℓ (q (t ^ j)) (φ l) (hφ l)
  choose f hf using fun i => hp (x i)
  choose g hg using fun l => hp (y l)
  refine ⟨f, g, jet_minor q t j ht hk hs _ ?_⟩
  intro i l
  rw [Matrix.of_apply, hH, hf, hg, hy, hd]
  split <;> simp

variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem top_bound (q : R →+* S) (t : R) (j r : ℕ) (ht : IsNilpotent t)
    (hk : ∀ a : R, q a = 0 → t ^ (j+1) ∣ a)
    (hs : t ^ (j * (r+1)) ≠ 0)
    (μ : S →ₗ[K] K) (ℓ : B →ₗ[S] S)
    (hμ : ∀ s, (∀ a, μ (a * s) = 0) → s = 0)
    (hℓ : ∀ y, (∀ x, ℓ (x * y) = 0) → y = 0)
    (p : U → B) (hp : Function.Surjective p) (H : U → U → R)
    (hH : ∀ u v, q (H u v) = ℓ (p u * p v))
    (π : B →ₗ[K] V) (hπ : Function.Surjective π)
    (hπs : ∀ (a : S) (z : B), π (a • z) = μ (a * q (t ^ j)) • π z)
    (hm : ∀ f g : Fin (r+1) → U, (Matrix.of fun i l => H (f i) (g l)).det = 0) :
    Module.finrank K V ≤ r := by
  by_contra! hh
  let b := Module.finBasis K V
  let e := Fin.castLEEmb (show r+1 ≤ Module.finrank K V from hh)
  choose x hx using fun i => hπ (b (e i))
  let φ : Fin (r+1) → Module.Dual K B := fun i => (b.coord (e i)).comp π
  have hs' : t ^ (j * Fintype.card (Fin (r+1))) ≠ 0 := by simpa using hs
  have hφ (i : Fin (r+1)) (a : S) (z : B) :
      φ i (a • z) = μ (a * q (t ^ j)) * φ i z := by simp [φ, hπs]
  have hd (i l : Fin (r+1)) : φ l (x i) = if i = l then 1 else 0 := by
    simp [φ, hx, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  obtain ⟨f, g, hd'⟩ := high_minor q t j ht hk hs' μ ℓ hμ hℓ p hp H hH x φ hφ hd
  exact hd' (hm f g)

end MomentTrace
end KSFinal
