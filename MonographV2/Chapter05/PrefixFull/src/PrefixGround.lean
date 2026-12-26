import PrefixCutSpace
import PrefixFamilyModel
import PrefixSemiField
import MatrixCertificates.MultiplicationChartDiscard
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Matrix.Normed

/-! A four-gate family supplies a finite field of constants and a rank
allowance at the cut. Redundant products are removed before the exclusion. -/

open Polynomial Set Filter Topology
open MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.ReverseBounds MultiplicationBudget.DropUnion
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open scoped Matrix.Norms.Elementwise
namespace MF25.PrefixFreedom
noncomputable section

theorem generated_countable (c : Finset ℝ) : Countable (generated c) := by
  exact Cardinal.mk_le_aleph0_iff.mp ((IntermediateField.cardinalMk_adjoin_le ℚ (c : Set ℝ)).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

/-- The Baire argument works over any countable intermediate field. -/
theorem independent_dense_over (F : IntermediateField ℚ ℝ) [Countable F] {N : ℕ} :
    Dense {y : Fin N → ℝ | AlgebraicIndependent F y} := by
  let _ : Countable (MvPolynomial (Fin N) F) := Cardinal.mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let E := {p : MvPolynomial (Fin N) F // p ≠ 0}
  let U (p : E) := {y : Fin N → ℝ | MvPolynomial.aeval y p.val ≠ 0}
  have hh (p : E) (y : Fin N → ℝ) : MvPolynomial.aeval y p.val =
      MvPolynomial.eval y (MvPolynomial.map (algebraMap F ℝ) p.val) := by
    rw [MvPolynomial.aeval_def,MvPolynomial.eval_map]
  have ho (p : E) : IsOpen (U p) := by
    simp only [U,hh]
    exact isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hd (p : E) : Dense (U p) := by
    rw [dense_iff_inter_open]
    intro T ht hne
    by_contra he
    apply p.property
    apply MvPolynomial.map_injective (algebraMap F ℝ) (algebraMap F ℝ).injective
    rw [map_zero]
    refine Dimension.zero_of_vanish_on_open _ ht hne fun y hy => ?_
    rw [← hh]
    exact Classical.byContradiction fun h => he ⟨y,hy,h⟩
  apply (dense_iInter_of_isOpen ho hd).mono
  intro y hy
  rw [Set.mem_iInter] at hy
  rw [Set.mem_ofPred_eq,algebraicIndependent_iff_injective_aeval]
  intro p q he
  by_contra hp
  exact hy ⟨p-q,sub_ne_zero.mpr hp⟩ (by
    change MvPolynomial.aeval y (p-q) = 0
    rw [map_sub,he,sub_self])

abbrev CutArray (N : ℕ) := Matrix (Fin (N+1)) (Fin (N+1)) ℝ

def RepresentsSpace (N : ℕ) (V : Space ℝ) (P : CutArray N) : Prop :=
  ∀ p : ℝ[X], p ∈ V ↔ p.natDegree ≤ N ∧
    (fun i : Fin (N+1) => p.coeff i.val) ∈ LinearMap.range P.mulVecLin

variable {N : ℕ}

def cutCoordinates : CutArray N →ₗ[ℝ] (Fin ((N+1)*(N+1)) → ℝ) where
  toFun P j := P (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cut_defined {V : Space ℝ} {P : CutArray N} (hP : RepresentsSpace N V P)
    {s : Finset ℝ} (hs : ∀ i j, P i j ∈ s) : Defined (generated s) V := by
  intro T hT f p hp
  obtain ⟨hd,x,hx⟩ := (hP p).mp hp
  apply (hP _).mpr
  refine ⟨degree_act f hd, fun j => (f (x j) : ℝ), ?_⟩
  funext i
  have eq : (∑ j, P i j * x j) = p.coeff i.val := congrFun hx i
  change (∑ j, P i j * (f (x j) : ℝ)) = (act f p).coeff i.val
  rw [coeff_act,← eq,map_sum]
  simp only [IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let a : T := ⟨P i j,hT (in_generated (hs i j))⟩
  have ha : P i j * x j = a • x j := rfl
  rw [ha,map_smul]
  rfl

theorem family_cut_field_general {A : Set (CutArray N)} {h : ℕ} (hA : Semi (fun P => P ∈ A))
    (hd : dimension A ≤ h) :
    ∃ c : Finset ℝ, ∀ P ∈ A, ∀ V, RepresentsSpace N V P → CutSmall (generated c) h V := by
  classical
  have hproj := semi_image hA (PMap.linear (cutCoordinates (N:=N)))
  have hdim := (dimension_linear_image_le cutCoordinates A).trans hd
  obtain ⟨c,hc⟩ := semi_family_rank hproj hdim
  refine ⟨c,fun P hp V hrep => ?_⟩
  let s := Finset.univ.image (cutCoordinates P)
  refine ⟨s,cut_defined hrep ?_,?_⟩
  · intro i j
    apply Finset.mem_image.mpr
    refine ⟨finProdFinEquiv (i,j),Finset.mem_univ _,?_⟩
    change P (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = P i j
    rw [Equiv.symm_apply_apply]
  · simpa [trRank,s] using hc (cutCoordinates P) ⟨P,hp,rfl⟩


theorem family_cut_field {A : Set CutMat} {h : ℕ} (hA : Semi (fun P => P ∈ A))
    (hd : dimension A ≤ h) :
    ∃ c : Finset ℝ, ∀ P ∈ A, ∀ V, CutRep V P → CutSmall (generated c) h V :=
  family_cut_field_general (N:=16) hA hd

#print axioms family_cut_field_general
#print axioms family_cut_field
end
end MF25.PrefixFreedom
