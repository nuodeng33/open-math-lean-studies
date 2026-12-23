module

public import StructureCompetition.SignedGluing.SignedPair

/-!
# Unrestricted weak data for the scalar comparison

SIGNED-GLUING.md §4. The input pair is centered and monic in the
standard prefix with h nonzero. No competing-history guard or product
mark is assumed. Both tests take the actual octic H.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

structure Witness where
  P : Prefix
  F : ℝ[X]
  G : ℝ[X]
  w : ℝ[X]
  s : ℝ
  t : ℝ
  standard : StandardPair F G
  first : F ∈ P.V*P.V
  second : G ∈ P.V*P.V
  old : w ∈ P.V
  regular : P.h ≠ 0
  distinct : s ≠ t

abbrev TestPair := Bool → TrialSpace
abbrev Code := TestPair × Ambient × ℝ × ℝ

def Witness.family (d : Witness) : TestPair := tests d.F d.G d.P.H d.P.H d.s d.t
def Witness.code (d : Witness) : Code := (d.family,coefficients d.w,d.s,d.t)
def Witness.output (d : Witness) := d.F*d.G+d.w
def Witness.loss (d : Witness) := rate (residue d.P) (epsilon d.family)

variable (d : Witness)

theorem Witness.test (i : Bool) : TestPoint d.P (d.family i) :=
  tests_weak d.standard d.first d.second d.regular (by simp) (by simp) d.s d.t i

theorem Witness.output_degree : d.output.natDegree = 44 := by
  simpa only [output,map_one,one_mul] using
    d.standard.product_degree one_ne_zero (bounded_V _ _ d.old)

theorem Witness.loss_nonneg : 0 ≤ d.loss := rate_nonneg _ (epsilon_nonneg _)

def ready (x : Code) := (∀ i, window (x.1 i)) ∧ x.2.2.1 ≠ x.2.2.2

theorem Witness.ready_code : ready d.code :=
  ⟨fun i => (d.test i).regular,d.distinct⟩

theorem preimage_all {A B ι : Type*} [TopologicalSpace A] [TopologicalSpace B] [Finite ι]
    {p : B → Prop} (h : IsOpen {x | p x}) {f : A → ι → B} (hf : Continuous f) :
    IsOpen {x | ∀ i, p (f x i)} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => h.preimage ((continuous_apply i).comp hf)

theorem ready_open : IsOpen {x | ready x} := by
  have h₁ := preimage_all window_open (f:=fun x : Code => x.1) continuous_fst
  have h₂ : IsOpen {x : Code | x.2.2.1 ≠ x.2.2.2} :=
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  exact h₁.inter h₂

end
end StructureCompetition.SignedGluing
