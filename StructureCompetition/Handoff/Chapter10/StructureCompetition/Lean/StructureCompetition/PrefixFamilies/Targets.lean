module

public import StructureCompetition.PrefixFamilies.Elimination
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Algebra.Polynomial.BigOperators

/-! PREFIX-CONTACT §1. Exact-degree Euclidean images, keeping the leading coefficient. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

abbrev VectorAt (r : ℕ) := Fin (r+1) → ℝ

def vector (r : ℕ) (p : ℝ[X]) : VectorAt r := fun i => p.coeff i.val
def domain (r : ℕ) : Set (VectorAt r) := {v | v (Fin.last r) ≠ 0}
def image (Θ : Set Parameters) (j r : ℕ) : Set (VectorAt r) :=
  {v | ∃ p, p.natDegree = r ∧ p ≠ 0 ∧ attainable Θ j p ∧ vector r p = v}
def hasOpen (Θ : Set Parameters) (j r : ℕ) := (interior (image Θ j r)).Nonempty
def hasDense (Θ : Set Parameters) (j r : ℕ) := domain r ⊆ closure (image Θ j r)

variable {r j : ℕ} {Θ : Set Parameters}

theorem domain_open (r : ℕ) : IsOpen (domain r) :=
  isOpen_ne_fun (continuous_apply (Fin.last r)) continuous_const

theorem domain_nonempty (r : ℕ) : (domain r).Nonempty := ⟨fun _ => 1,one_ne_zero⟩

theorem image_subset (Θ : Set Parameters) (j r : ℕ) : image Θ j r ⊆ domain r := by
  rintro _ ⟨p,h,nz,_,rfl⟩
  change p.coeff r ≠ 0
  rw [←h]
  exact leadingCoeff_ne_zero.mpr nz

def polynomial (x : VectorAt r) : ℝ[X] := ∑ i : Fin (r+1), C (x i) * X^i.val

theorem polynomial_coeff (x : VectorAt r) (i : Fin (r+1)) :
    (polynomial x).coeff i = x i := by
  rw [polynomial,finsetSum_coeff]
  simp [coeff_C_mul,coeff_X_pow,← Fin.ext_iff]

theorem polynomial_degree {x : VectorAt r} (h : x ∈ domain r) :
    (polynomial x).natDegree = r ∧ polynomial x ≠ 0 := by
  have last : (polynomial x).coeff r ≠ 0 := (polynomial_coeff x (Fin.last r)).trans_ne h
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ last,fun hz => last (by rw [hz,coeff_zero])⟩
  unfold polynomial
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow];omega)

theorem complete_image (all : ∀ Y : ℝ[X], Y.natDegree = r → attainable Θ j Y) :
    image Θ j r = domain r := by
  refine Set.Subset.antisymm (image_subset ..) ?_
  intro x hx
  obtain ⟨d,nz⟩ := polynomial_degree hx
  exact ⟨_,d,nz,all _ d,funext (polynomial_coeff x)⟩

theorem complete_max (eq : image Θ j r = domain r) : hasOpen Θ j r ∧ hasDense Θ j r := by
  simp only [hasOpen,hasDense,eq,(domain_open r).interior_eq]
  exact ⟨domain_nonempty _,subset_closure⟩

theorem hasOpen.bound (h : hasOpen Θ j r) : r ≤ 6*2^j := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨p,d,_,⟨_,_,hr⟩,_⟩ := interior_subset hx
  exact d ▸ hr.bound

theorem hasDense.nonempty (h : hasDense Θ j r) : (image Θ j r).Nonempty :=
  closure_nonempty_iff.mp ((domain_nonempty r).mono h)

theorem hasDense.bound (h : hasDense Θ j r) : r ≤ 6*2^j := by
  obtain ⟨_,p,d,_,⟨_,_,hr⟩,_⟩ := h.nonempty
  exact d ▸ hr.bound

theorem twelve_maxima (hne : Θ.Nonempty) :
    IsGreatest {r | hasOpen Θ 1 r} 12 ∧ IsGreatest {r | hasDense Θ 1 r} 12 := by
  obtain ⟨θ,hθ⟩ := hne
  have all : image Θ 1 12 = domain 12 := complete_image fun Y d =>
    ⟨θ,hθ,exact_one θ (by omega) d.le⟩
  obtain ⟨op,dn⟩ := complete_max all
  exact ⟨⟨op,fun _ h => hasOpen.bound h⟩,⟨dn,fun _ h => hasDense.bound h⟩⟩

end
end StructureCompetition.PrefixFamilies
