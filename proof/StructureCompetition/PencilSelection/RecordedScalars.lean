module

public import StructureCompetition.PencilSelection.ColumnStep
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Counting recorded real parameters by algebraic independence

SEVEN-FLAG.md §1. Specialize the recorded-field argument of
Monograph/ReverseBounds/Parameters.lean to the ordinary real
coefficient space. Only the original rational structure of
the real numbers is needed here.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev scalars (s : Finset ℝ) := IntermediateField.adjoin ℚ (s : Set ℝ)
def Known (s : Finset ℝ) (p : ℝ[X]) := ∀ j, p.coeff j ∈ scalars s
def Recorded (s : Finset ℝ) (D : Finset ℕ) (e : ℕ → ℝ[X]) := ∀ i ∈ D, Known s (e i)

variable {s t : Finset ℝ} {a : ℝ} {p q : ℝ[X]}

theorem scalars_mono (h : s ⊆ t) : scalars s ≤ scalars t :=
  IntermediateField.adjoin.mono ℚ _ _ h

theorem scalar_recorded (h : a ∈ s) : a ∈ scalars s :=
  IntermediateField.subset_adjoin ℚ _ h

theorem scalar_algebraic (h : a ∈ scalars s) :
    IsAlgebraic (Algebra.adjoin ℚ (s : Set ℝ)) a := by
  let A := Algebra.adjoin ℚ (s : Set ℝ)
  have ha (b : ℝ) (hb : b ∈ A) : IsAlgebraic A b :=
    isAlgebraic_algebraMap (A := ℝ) (⟨b,hb⟩ : A)
  induction h using IntermediateField.adjoin_induction with
  | mem b hb => exact ha b (Algebra.subset_adjoin hb)
  | algebraMap c => exact ha _ (A.algebraMap_mem c)
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ _ _ hx hy => exact hx.mul hy
  | inv _ _ hx => exact hx.inv

theorem forty_five_parameters (hi : AlgebraicIndependent ℚ (fun j : Fin 45 => p.coeff j.val))
    (h : Known s p) : 45 ≤ s.card := by
  let v (j : Fin 45) := p.coeff j.val
  let M := AlgebraicIndependent.matroid ℚ ℝ
  have hv : M.Indep (Set.range v) :=
    AlgebraicIndependent.matroid_indep_iff.mpr
      ((algebraicIndependent_subtype_range hi.injective).mpr hi)
  have he : Set.range v ⊆ M.closure (s : Set ℝ) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (scalar_algebraic (h i.val))
  have hd := M.eRk_mono he
  rw [M.eRk_closure_eq,hv.eRk_eq_encard,hi.injective.encard_range,
    ENat.card_eq_coe_fintype_card,Fintype.card_fin] at hd
  have hb := hd.trans (M.eRk_le_encard _)
  rw [Set.encard_coe_eq_coe_finsetCard] at hb
  exact_mod_cast hb

theorem Known.mono (h : Known s p) (he : s ⊆ t) : Known t p :=
  fun _ => scalars_mono he (h _)

theorem Known.add (h : Known s p) (g : Known s q) : Known s (p+q) := by
  intro j
  rw [coeff_add]
  exact (scalars s).add_mem (h _) (g _)

theorem Known.sub (h : Known s p) (g : Known s q) : Known s (p-q) := by
  intro j
  rw [coeff_sub]
  exact (scalars s).sub_mem (h _) (g _)

theorem Known.scale (h : Known s p) (ha : a ∈ scalars s) : Known s (C a*p) := by
  intro j
  rw [coeff_C_mul]
  exact (scalars s).mul_mem ha (h _)

theorem Known.monic (h : Known s p) (j : ℕ) : Known s (monicAt j p) :=
  h.scale ((scalars s).inv_mem (h _))

theorem Known.mul (h : Known s p) (g : Known s q) : Known s (p*q) := by
  intro j
  rw [coeff_mul]
  exact (scalars s).sum_mem (fun _ _ => (scalars s).mul_mem (h _) (g _))

theorem known_X_pow (s : Finset ℝ) (i : ℕ) : Known s (X^i) := by
  intro j
  rw [coeff_X_pow]
  split
  · exact (scalars s).one_mem
  exact (scalars s).zero_mem

end
end StructureCompetition.PencilSelection
