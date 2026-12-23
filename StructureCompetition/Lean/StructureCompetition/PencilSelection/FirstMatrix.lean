module

public import StructureCompetition.PencilSelection.FirstDot

/-!
# A first-factor certificate over a real coefficient ball

PENCIL-SELECTION.md §4. The contraction argument certifies an open
set in the image of the actual first factor. It needs no variation of
the prescribed quartic coefficient.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def firstRowValue (w : List ℤ) (x : FirstVector) :=
  ∑ j : Fin 23, jetScalar (w[j.val]?.getD 0)*x j

def firstMultiplier (W : ℕ → List ℤ) : FirstVector →ₗ[ℝ] FirstVector where
  toFun x i := firstRowValue (W i.val) x
  map_add' x y := by ext i;simp [firstRowValue,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [firstRowValue,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)

def checkFirstRow (s w : List ℤ) (i : ℕ) : Bool :=
  decide (w.length = 23) &&
    w.all (fun a => decide (a.natAbs ≤ jetUnit*2^26)) &&
    firstTestRow (jetDot w (jetF (jetParam s))) i

variable {s w : List ℤ} {W : ℕ → List ℤ}

theorem firstRowValue_coeffs (hw : w.length = 23) (z : SeedVector) :
    firstRowValue w (firstMap z) = weightedCoeffs w (seedF z) := by
  rw [weighted_sum,hw,← Fin.sum_univ_eq_sum_range]
  rfl

theorem firstRow_models (hs : seedGood s) (hw : w.length = 23) (ha : safeWeights w) :
    JetModels (seedPoint s) (jetDot w (jetF (jetParam s)))
      (fun z => firstRowValue w (firstMap z)) := by
  simp_rw [firstRowValue_coeffs hw]
  exact hs.first.dot ha

theorem checkFirstRow_spec {i : Fin 23} (h : checkFirstRow s w i.val = true) :
    (w.length = 23 ∧ safeWeights w) ∧ FirstChecked (jetDot w (jetF (jetParam s))) i := by
  simp only [checkFirstRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨h.1,firstTestRow_spec h.2⟩

theorem first_certified (hs : seedGood s)
    (hw : checkCount (fun i => checkFirstRow s (W i) i) 23 = true) :
    FirstError (firstMultiplier W) (firstChart (seedPoint s)) := by
  constructor
  intro x hx y hy
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  have hc := checkFirstRow_spec (i := i) ((checkCount_spec _ _).mp hw i.val i.isLt)
  exact hc.2.error (firstRow_models hs hc.1.1 hc.1.2) hx hy

end
end StructureCompetition.PencilSelection
