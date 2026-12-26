module

public import OrderedB.Dominance
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import MatrixCertificates.MultiplicationDichotomy

/-! Rational function fields for the unrestricted ordered 33-parameter map. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology MvPolynomial IntermediateField
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

open scoped nonZeroDivisors

theorem independent_dense {n : ℕ} : Dense {y : Fin n → ℝ | AlgebraicIndependent ℚ y} := by
  have : Countable (MP n) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    exact MvPolynomial.cardinalMk_le_max.trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  let E := {p : MP n // p ≠ 0}
  let U (p : E) := {y : Fin n → ℝ | aeval y p.val ≠ 0}
  have hh (p : E) (y : Fin n → ℝ) : aeval y p.val =
      eval y (MvPolynomial.map (algebraMap ℚ ℝ) p.val) := by
    rw [aeval_def,eval_map]
  have ho (p : E) : IsOpen (U p) := by
    simp only [U,hh]
    exact isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hd (p : E) : Dense (U p) := by
    rw [dense_iff_inter_open]
    intro T ht hne
    by_contra he
    apply p.property
    apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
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
    change aeval y (p-q) = 0
    rw [map_sub,he,sub_self])

theorem raw_map {K E : Type*} [CommRing K] [CommRing E] (f : K →+* E) (w : Slots K) :
    (raw w).map f = raw (f ∘ w) := by
  have h := program_map (fun p : Polynomial K => p.map f)
    (fun _ _ => Polynomial.map_add f) (fun _ _ => Polynomial.map_mul f)
    (Polynomial.C ∘ w) 0 1 Polynomial.X
  simpa only [raw,Function.comp_def,Polynomial.map_C,Polynomial.map_zero,
    Polynomial.map_one,Polynomial.map_X] using h

theorem map_vec {K E : Type*} [CommRing K] [CommRing E] (f : K →+* E) (w : Slots K) :
    f ∘ vec (raw w) = vec (raw (f ∘ w)) := by
  funext i
  rw [← raw_map,Function.comp_apply,vec,vec,Polynomial.coeff_map]

abbrev Lfield := FractionRing (MP 33)

def generators : Slots Lfield := algebraMap (MP 33) Lfield ∘ MvPolynomial.X
def family : Slots Lfield := vec (raw generators)

def Kfield : IntermediateField ℚ Lfield := IntermediateField.adjoin ℚ (Set.range family)
def N : ℕ := Module.finrank Kfield Lfield

theorem family_independent : AlgebraicIndependent ℚ family := by
  obtain ⟨y,hy₁,hy⟩ := dense_iff_inter_open.mp independent_dense
    (interior (Set.range (outputs false))) isOpen_interior
    ⟨_,mem_interior_iff_mem_nhds.mpr (certificate false).2.2⟩
  obtain ⟨v,rfl⟩ := interior_subset hy₁
  let F : Slots (MP 33) := vec (raw (MvPolynomial.X : Slots (MP 33)))
  have hF : AlgebraicIndependent ℚ F := by
    let e := (aeval (weights false v) : MP 33 →ₐ[ℚ] ℝ)
    have hx : e.toRingHom ∘ (MvPolynomial.X : Slots (MP 33)) = weights false v :=
      funext (fun i => MvPolynomial.aeval_X _ _)
    have h : e ∘ F = outputs false v := by
      change e.toRingHom ∘ vec (raw (MvPolynomial.X : Slots (MP 33))) = _
      rw [map_vec,hx]
      rfl
    rw [Set.mem_ofPred_eq,← h,algebraicIndependent_iff_injective_aeval] at hy
    rw [algebraicIndependent_iff_injective_aeval]
    intro p q he
    apply hy
    simpa only [comp_aeval_apply,Function.comp_def] using! congrArg e he
  have hi := IsFractionRing.injective (MP 33) Lfield
  have h := hF.map (f := IsScalarTower.toAlgHom ℚ (MP 33) Lfield) hi.injOn
  change AlgebraicIndependent ℚ (algebraMap (MP 33) Lfield ∘ vec (raw (MvPolynomial.X : Slots (MP 33)))) at h
  rw [map_vec] at h
  exact h

theorem degree_finite : FiniteDimensional Kfield Lfield := by
  have : Algebra.IsAlgebraic (MP 33) Lfield := IsLocalization.isAlgebraic Lfield (MP 33)⁰
  have hx : IsTranscendenceBasis ℚ generators :=
    (IsTranscendenceBasis.mvPolynomial (Fin 33) ℚ).algebraMap_comp
  have hb := family_independent.isTranscendenceBasis_of_trdeg_le_of_finite
    hx.cardinalMk_eq_trdeg.symm.le
  have : Algebra.IsAlgebraic Kfield Lfield := hb.isAlgebraic_field
  have : Algebra.EssFiniteType (MP 33) Lfield := .of_isLocalization _ (MP 33)⁰
  have : Algebra.EssFiniteType ℚ Lfield := .comp ℚ (MP 33) _
  have : Algebra.EssFiniteType Kfield Lfield := .of_comp ℚ Kfield Lfield
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem degree_positive : 0 < N := by
  have := degree_finite
  exact Module.finrank_pos

end
end MultiplicationBudget.OrderedB
