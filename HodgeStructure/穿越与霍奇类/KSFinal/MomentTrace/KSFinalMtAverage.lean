import KSFinalMtIdem
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace KSFinal
namespace MomentTrace



variable {G ι A Z K : Type*} [Group G] [Fintype G] [MulAction G ι]
variable [Field K] [CharZero K]

/-- We use the sum and divide only once, at the rational descent step. -/
noncomputable def orbitSum (G : Type*) [Group G] [Fintype G] [MulAction G ι]
    (w : ι → K) (i : ι) : K := ∑ g : G, w (g • i)

omit [CharZero K] in
theorem orbit_const (w : ι → K) (i j : ι) (h : ∃ g : G, g • i = j) :
    orbitSum G w i = orbitSum G w j := by
  obtain ⟨g, rfl⟩ := h
  unfold orbitSum
  simpa only [Equiv.coe_mulRight, mul_smul] using
    (Equiv.sum_comp (Equiv.mulRight g) (fun a : G => w (a • i))).symm

omit [CharZero K] in
theorem orbit_factor (G : Type*) [Group G] [Fintype G] [MulAction G ι]
    (p : ι → A) (hp : Function.Surjective p)
    (ht : ∀ i j, p i = p j → ∃ g : G, g • i = j) (w : ι → K) :
    ∃ d : A → K, ∀ i, orbitSum G w i = d (p i) := by
  choose f hf using hp
  exact ⟨fun a => orbitSum G w (f a),
    fun i => orbit_const w i (f (p i)) (ht i _ (hf _).symm)⟩

variable [Fintype ι] [Algebra ℚ K]

omit [CharZero K] in
/-- Average the values with the original row positions fixed.
In particular no invariance of the specialization map is required. -/
theorem fixed_positions (w : ι → K) (M : Z → ι → ℚ) (x : Z → ℚ)
    (v : K) (σ : G → K ≃ₐ[ℚ] K) (hv : ∀ g, σ g v = v)
    (hw : ∀ g i, σ g (w i) = w (g • i))
    (he : ∀ z, ∑ i, (M z i) • w i = (x z) • v) (z : Z) :
    ∑ i, (M z i) • orbitSum G w i = (x z) • ((Fintype.card G : K) * v) := by
  have hrow (g : G) : ∑ i, (M z i) • w (g • i) = (x z) • v := by
    simpa only [map_sum, map_smul, hw, hv] using congrArg (σ g) (he z)
  simp only [orbitSum, Algebra.smul_def, Finset.mul_sum] at hrow ⊢
  rw [Finset.sum_comm]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [CharZero K] in
theorem descend_rows (d : A → K) (p : ι → A) (M : Z → ι → ℚ) (x : Z → ℚ)
    (v : K) (hv : v ≠ 0)
    (h : ∀ z, ∑ i, (M z i) • d (p i) = (x z) • v) :
    ∃ c : A → ℚ, ∀ z, ∑ i, M z i * c (p i) = x z := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ hv
  refine ⟨fun a => f (d a), fun z => ?_⟩
  simpa only [map_sum, map_smul, hf, smul_eq_mul, mul_one] using congrArg f (h z)

/-- A projected linear test can be descended even when the nonzero input
multiplicity is in a field much larger than the rationals. -/
theorem rational_orbit (p : ι → A) (hp : Function.Surjective p)
    (ht : ∀ i j, p i = p j → ∃ g : G, g • i = j)
    (w : ι → K) (M : Z → ι → ℚ) (x : Z → ℚ)
    (v : K) (hv : v ≠ 0) (σ : G → K ≃ₐ[ℚ] K) (hf : ∀ g, σ g v = v)
    (hw : ∀ g i, σ g (w i) = w (g • i))
    (he : ∀ z, ∑ i, (M z i) • w i = (x z) • v) :
    ∃ c : A → ℚ, ∀ z, ∑ i, M z i * c (p i) = x z := by
  obtain ⟨d, hd⟩ := orbit_factor G p hp ht w
  have hc : (Fintype.card G : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine descend_rows d p M x _ (mul_ne_zero hc hv) ?_
  intro z
  simpa only [hd] using fixed_positions w M x v σ hf hw he z

end MomentTrace
end KSFinal
