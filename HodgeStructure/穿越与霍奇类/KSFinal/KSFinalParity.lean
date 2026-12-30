import KSFinalPeriod
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.ExteriorPower.Basic

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


def antipodal (Q : QuadraticForm K M) : Q →qᵢ Q :=
  ⟨-LinearMap.id, fun x => Q.map_neg x⟩

theorem map_antipodal (Q : QuadraticForm K M) :
    CliffordAlgebra.map (antipodal Q) = involute := by
  ext v
  change CliffordAlgebra.map (antipodal Q) (ι Q v) = involute (ι Q v)
  rw [map_apply_ι, involute_ι]
  exact map_neg (ι Q) v

theorem exterior_antipodal :
    ExteriorAlgebra.map (-LinearMap.id : M →ₗ[K] M) = involute :=
  map_antipodal 0

variable [Invertible (2 : K)]

theorem involute_exterior (Q : QuadraticForm K M) (w : CliffordAlgebra Q) :
    equivExterior Q (involute w) = involute (equivExterior Q w) := by
  rw [← map_antipodal, exterior_natural]
  exact DFunLike.congr_fun exterior_antipodal _

theorem exterior_inv_involute (Q : QuadraticForm K M) (a : ExteriorAlgebra K M) :
    involute ((equivExterior Q).symm a) = (equivExterior Q).symm (involute a) := by
  apply (equivExterior Q).injective
  rw [involute_exterior,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem involute_fixed_even {x : CliffordAlgebra Q} (h : involute x = x) :
    x ∈ even Q := by
  obtain ⟨e,o,he,_⟩ := Submodule.existsUnique_add_of_isCompl (evenOdd_isCompl Q) x
  rw [← he] at h ⊢
  rw [map_add, involute_eq_of_mem_even e.property, involute_eq_of_mem_odd o.property] at h
  have hy : o.val = 0 := by
    have hn : -o.val = o.val := add_left_cancel h
    have hz : (2:K) • o.val = 0 := by rw [two_smul] ; exact (congrArg (· + o.val) hn.symm).trans (neg_add_cancel o.val)
    exact (smul_eq_zero.mp hz).resolve_left (Invertible.ne_zero _)
  rw [hy,add_zero]
  exact e.property

omit [Invertible (2 : K)] in
theorem wedge_degree {j : ℕ} (a : ⋀[K]^j M) :
    a.val ∈ evenOdd (0 : QuadraticForm K M) j :=
  (le_iSup (fun n : {n : ℕ // (n : ZMod 2) = j} =>
      LinearMap.range (ι (0 : QuadraticForm K M)) ^ n.val) ⟨j,rfl⟩) a.property

def rightLetter (Q : QuadraticForm K M) (u : M) (j : ℕ) : CliffordAlgebra Q :=
  if (j : ZMod 2) = 0 then 1 else ι Q u

omit [Invertible (2 : K)] in
theorem rightLetter_inj (u : M) (hu : Q u ≠ 0) (j : ℕ) :
    Function.Injective (fun x => x * rightLetter Q u j) := by
  intro x y h
  by_cases hv : (j : ZMod 2) = 0
  · simpa [rightLetter,hv] using h
  simp only [rightLetter,ite_eq_right hv] at h
  have h' := congrArg (· * ι Q u) h
  simp only [mul_assoc,ι_sq_scalar] at h'
  rw [← Algebra.commutes (Q u) x, ← Algebra.commutes (Q u) y,
    ← Algebra.smul_def, ← Algebra.smul_def] at h'
  exact smul_right_injective _ hu h'

def embedAlt (Q : QuadraticForm K M) (j : ℕ) : (⋀[K]^j M) →ₗ[K] CliffordAlgebra Q :=
  (equivExterior Q).symm.toLinearMap.comp (ExteriorAlgebra.exteriorPower K j M).subtype

theorem even_output (u : M) (j : ℕ) (a : ⋀[K]^j M) (x : even Q) :
    embedAlt Q j a * x.val * rightLetter Q u j ∈ even Q := by
  apply involute_fixed_even
  rw [map_mul,map_mul, involute_eq_of_mem_even (show x.val ∈ evenOdd Q 0 from x.property)]
  have h := wedge_degree a
  change involute ((equivExterior Q).symm a.val) * x.val * _ = _
  rw [exterior_inv_involute]
  by_cases hj : (j : ZMod 2) = 0
  · rw [hj] at h
    rw [involute_eq_of_mem_even h, rightLetter, ite_eq_left hj, map_one]
    rfl
  · have ha : (j : ZMod 2) = 1 := by
      have z : ∀ i : ZMod 2, i ≠ 0 → i = 1 := by decide
      exact z _ hj
    rw [ha] at h
    rw [involute_eq_of_mem_odd h, rightLetter, ite_eq_right hj, involute_ι, map_neg,
      neg_mul, neg_mul_neg]
    rfl

end
end KSFinal
