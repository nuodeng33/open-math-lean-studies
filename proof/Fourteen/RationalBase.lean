module

public import Fourteen.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Expansion over a subfield

A K-linear retraction from ℝ to K takes a real expansion of a vector with coordinates
in K to an expansion over K whenever the basis columns also have coordinates in K.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen

lemma subfield_expansion (K : Subfield ℝ) {b : Fin 5 → Vec} (hb : LinearIndependent ℝ b)
    (hq : ∀ i k, b i k ∈ K) {x : Vec} (hx : ∀ k, x k ∈ K) :
    ∃ c : Fin 5 → ℝ, (∀ i, c i ∈ K) ∧ ∑ i, c i • b i = x := by
  obtain ⟨T, _, hT⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule K ℝ) →ₗ[K] K) (v := 1) (by simp) 1
  have hmul (a r : ℝ) (hr : r ∈ K) : K.subtype (T (a * r)) = K.subtype (T a) * r := by
    have h : a * r = (⟨r, hr⟩ : K) • a := by
      rw [Subfield.smul_def, smul_eq_mul, mul_comm]
    rw [h, map_smul, smul_eq_mul, map_mul, mul_comm]
    rfl
  have hfix (r : ℝ) (hr : r ∈ K) : K.subtype (T r) = r := by
    simpa [hT] using hmul 1 r hr
  have hcard : Fintype.card (Fin 5) = Module.finrank ℝ Vec := by simp [Vec]
  let B := basisOfLinearIndependentOfCardEqFinrank hb hcard
  let c : Fin 5 → ℝ := B.repr x
  have he : ∑ i, c i • b i = x := by
    simpa only [B, c, coe_basisOfLinearIndependentOfCardEqFinrank] using B.sum_repr x
  refine ⟨fun i ↦ K.subtype (T (c i)), fun i ↦ (T (c i)).property, ?_⟩
  funext k
  have he' : ∑ i, c i * b i k = x k := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun he k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ = ∑ i, K.subtype (T (c i * b i k)) := by
      exact Finset.sum_congr rfl fun i _ ↦ (hmul (c i) _ (hq i k)).symm
    _ = K.subtype (T (x k)) := by rw [← he', map_sum, map_sum]
    _ = x k := hfix _ (hx k)

lemma rational_expansion {b : Fin 5 → Vec} (hb : LinearIndependent ℝ b)
    (hq : ∀ i k, ∃ q : ℚ, (q : ℝ) = b i k)
    {x : Vec} (hx : ∀ k, ∃ q : ℚ, (q : ℝ) = x k) :
    ∃ c : Fin 5 → ℚ, ∑ i, (c i : ℝ) • b i = x := by
  obtain ⟨c, hc, he⟩ := subfield_expansion (algebraMap ℚ ℝ).fieldRange hb hq hx
  change ∀ i, ∃ q : ℚ, (q : ℝ) = c i at hc
  choose q hq' using hc
  exact ⟨q, by simpa only [hq'] using he⟩

end Fourteen
