import FamilyBound
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Ordinary matrix coordinates for the family of old spaces. In particular
one can take k = h + 1 and use the orthogonal projector of each space,
so no choice or variability of bases is charged as a parameter. -/
namespace MF25.FullOrbit.FamilyBound
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open MultiplicationBudget.DropUnion StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {h n d s r f : ℕ} {A : Set E} {V : E → Reg}

open scoped Matrix.Norms.Elementwise

abbrev ArrayAt (h k : ℕ) := Matrix (Fin (h+1)) (Fin k) ℝ
variable {k : ℕ}

/-- Membership in the column space in the ambient coefficient chart. -/
def oldSpace (P : ArrayAt h k) : Reg where
  carrier := {p | p.natDegree≤h ∧ vector h p ∈ LinearMap.range P.mulVecLin}
  zero_mem' := by
    refine ⟨by simp,?_⟩
    rw [show vector h (0:ℝ[X]) = 0 by ext; simp [vector]]
    exact Submodule.zero_mem _
  add_mem' := by
    rintro p q ⟨dp,hp⟩ ⟨dq,hq⟩
    refine ⟨(natDegree_add_le ..).trans (max_le dp dq),?_⟩
    rw [show vector h (p+q) = vector h p + vector h q by ext; simp [vector]]
    exact Submodule.add_mem _ hp hq
  smul_mem' := by
    rintro a p ⟨dp,hp⟩
    refine ⟨(natDegree_smul_le ..).trans dp,?_⟩
    rw [show vector h (a • p) = a • vector h p by ext; simp [vector]]
    exact Submodule.smul_mem _ a hp

theorem oldSpace_read (P : ArrayAt h k) (v : VectorAt h) :
    polynomial v ∈ oldSpace P ↔ ∃ x : Model k, P.mulVecLin x = v := by
  have hd : (polynomial v).natDegree ≤ h := by
    unfold polynomial
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow];omega)
  have eq : vector h (polynomial v) = v := funext (polynomial_coeff v)
  change (_ ∧ vector h (polynomial v) ∈ LinearMap.range P.mulVecLin) ↔ _
  rw [eq,and_iff_right hd]
  rfl

theorem matrix_incidence {D : Set (ArrayAt h k)} (ha : Semi (fun P => P ∈ D)) :
    Semi (incidence (h:=h) D oldSpace) := by
  let B := ArrayAt h k × VectorAt h
  have hm : PMap (fun z : B × Model k => z.1.1) := PMap.fst.comp PMap.fst
  have hv : PMap (fun z : B × Model k => z.1.1.mulVecLin z.2) := by
    apply pmap_real_pi
    intro i
    change IsPoly (fun z : B × Model k => ∑ j, z.1.1 i j * z.2 j)
    exact IsPoly.sum Finset.univ fun j _ =>
      ((PMap.proj j).comp ((PMap.proj i).comp hm)).scalar.mul
        ((PMap.proj j).comp PMap.snd).scalar
  have hr : Semi (fun z : B => ∃ x : Model k, z.1.mulVecLin x=z.2) :=
    (semi_eq hv (PMap.snd.comp PMap.fst)).exists_vector
  exact ((ha.preimage PMap.fst).and hr).congr fun z =>
    and_congr_right (fun _ => (oldSpace_read z.1 z.2).symm)

theorem matrix_B1 {D : Set (ArrayAt h k)} (ha : Semi (fun P => P ∈ D))
    (hf : dimension D ≤ f)
    (ho : ∀ P ∈ D, (1 : ℝ[X]) ∈ oldSpace P ∧ Module.finrank ℝ (oldSpace P) ≤ n)
    (hr : 3*h<r)
    (hit : (interior (outputs D oldSpace r)).Nonempty ∨ domain r ⊆ closure (outputs D oldSpace r)) :
    ∃ s : ℕ, r=2*s ∧ s ≤ 2*n-1+f :=
  two_product_B1 ha (matrix_incidence ha) hf (fun P p => ⟨fun _ hv => hv.1,ho P p⟩) hr hit

#print axioms matrix_incidence
#print axioms matrix_B1
end
end MF25.FullOrbit.FamilyBound
