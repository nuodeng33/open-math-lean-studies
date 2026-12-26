module

public import TensorFrontiers.TR10.HighDegree.Moments
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! A cyclic subspace drops dimension after a suitable shift of the operator. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

def orbit (A : Sq r) (v : Space r) : Plane r :=
  Submodule.span ℂ (Set.range fun k : ℕ => A^k *ᵥ v)

theorem orbit_mem (A : Sq r) (v : Space r) (k : ℕ) : A^k *ᵥ v ∈ orbit A v :=
  Submodule.subset_span ⟨k, rfl⟩

theorem orbit_self (A : Sq r) (v : Space r) : v ∈ orbit A v := by
  simpa using orbit_mem A v 0

theorem orbit_stable (A : Sq r) (v : Space r) :
    ∀ w ∈ orbit A v, A.mulVecLin w ∈ orbit A v := by
  change orbit A v ≤ (orbit A v).comap A.mulVecLin
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  change A *ᵥ (A^k *ᵥ v) ∈ orbit A v
  rw [mulVec_mulVec, ← pow_succ']
  exact orbit_mem _ _ _

theorem orbit_shift (A : Sq r) (v : Space r) (c : ℂ) :
    orbit A ((A - c • (1 : Sq r)) *ᵥ v) ≤
      (orbit A v).map (A - c • (1 : Sq r)).mulVecLin := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  refine ⟨A^k *ᵥ v, orbit_mem A v k, ?_⟩
  change (A - c • (1 : Sq r)) *ᵥ (A^k *ᵥ v) = A^k *ᵥ ((A - c • (1 : Sq r)) *ᵥ v)
  rw [mulVec_mulVec, mulVec_mulVec, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, ← pow_succ', ← pow_succ]

theorem orbit_drop (A : Sq r) (v : Space r) (hv : v ≠ 0) :
    ∃ c ∈ spectrum ℂ A.mulVecLin,
      finrank ℂ (orbit A ((A - c • (1 : Sq r)) *ᵥ v)) < finrank ℂ (orbit A v) := by
  let P := orbit A v
  have hne : P ≠ ⊥ := by
    intro he
    have hm : v ∈ P := orbit_self _ _
    rw [he] at hm
    exact hv hm
  have hn : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hne
  let L : P →ₗ[ℂ] P := A.mulVecLin.restrict (orbit_stable A v)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue L
  obtain ⟨z, hz⟩ := hc.exists_hasEigenvector
  have ha : A *ᵥ (z : Space r) = c • (z : Space r) :=
    congrArg Subtype.val hz.apply_eq_smul
  have hz0 : z ≠ 0 := (Module.End.hasEigenvector_iff.mp hz).2
  have hz' : Module.End.HasEigenvector A.mulVecLin c (z : Space r) := by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨ha, fun h => hz0 (Subtype.ext h)⟩
  refine ⟨c, Module.End.hasEigenvalue_iff_mem_spectrum.mp (Module.End.hasEigenvalue_of_hasEigenvector hz'), ?_⟩
  let D := (A - c • (1 : Sq r)).mulVecLin.domRestrict P
  have hker : (⊥ : Submodule ℂ P) < D.ker := by
    apply bot_lt_iff_ne_bot.mpr
    intro he
    have hinj := LinearMap.ker_eq_bot.mp he
    apply hz0
    apply hinj
    rw [map_zero]
    change (A - c • (1 : Sq r)) *ᵥ (z : Space r) = 0
    rw [sub_mulVec, smul_mulVec, one_mulVec, ha, sub_self]
  have hp := Submodule.finrank_lt_finrank_of_lt hker
  have hr := D.finrank_range_add_finrank_ker
  have hm := Submodule.finrank_mono (orbit_shift A v c)
  change finrank ℂ (orbit A _) ≤ finrank ℂ (Submodule.map _ P) at hm
  rw [← LinearMap.range_domRestrict] at hm
  change finrank ℂ (orbit A _) ≤ finrank ℂ D.range at hm
  change _ < finrank ℂ P
  exact lt_of_le_of_lt hm ((Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt hp)).trans_eq hr)

theorem orbit_open {α : Type} [TopologicalSpace α] (A : Sq r)
    {v : α → Space r} (hc : Continuous v) (x : α) :
    ∀ᶠ y in 𝓝 x, finrank ℂ (orbit A (v x)) ≤ finrank ℂ (orbit A (v y)) := by
  exact rank_open (fun z (i : ℕ) => A^i *ᵥ v z)
    (fun i => continuous_const.matrix_mulVec hc) x

end TensorFrontiers.TR10.HighDegree
