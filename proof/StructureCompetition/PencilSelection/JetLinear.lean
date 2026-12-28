module

public import StructureCompetition.PencilSelection.JetWeights

/-!
# The real linear map represented by the integer matrix

ONE-DIRECTION.md §1. The maximum norm on the 43 selected rows is
used both for the output and for the parameter box. Bounds for the
standard row functionals are taken before summation.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def rowValue (w : List ℤ) (x : SeedVector) :=
  ∑ j : Fin 43, jetScalar (w[j.val]?.getD 0)*x j

def seedMultiplier (W : ℕ → List ℤ) : SeedVector →ₗ[ℝ] SeedVector where
  toFun x i := rowValue (W i.val) x
  map_add' x y := by ext i;simp [rowValue,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [rowValue,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)

variable {w : List ℤ} {W : ℕ → List ℤ} {s : List ℤ}

theorem jet_sum_bound {f : Fin 43 → ℝ} {u : ℝ} (h : ∀ j, |f j| ≤ u) :
    |∑ j, f j| ≤ 43*u := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
    Finset.sum_le_card_nsmul Finset.univ (fun j => |f j|) u (fun j _ => h j)

theorem rowValue_coeffs (hw : w.length = 43) (z : SeedVector) :
    rowValue w (seedMap z) = weightedCoeffs w (seedY z) := by
  rw [weighted_sum,hw,← Fin.sum_univ_eq_sum_range]
  rfl

theorem rowValue_bound (hw : w.length = 43) (hs : safeWeights w) (x : SeedVector) :
    |rowValue w x| ≤ 2^32*‖x‖ := by
  apply le_trans (b := (43:ℝ)*(2^26*‖x‖))
  · apply jet_sum_bound
    intro j
    have he : j.val < w.length := by rw [hw];exact j.isLt
    rw [List.getElem?_eq_getElem he,Option.getD_some]
    apply abs_product_bound (jetScalar_le (hs _ (List.getElem_mem he)))
    exact slot_abs j.val x |>.trans' (by simp [slot])
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)

theorem multiplier_bound (hw : ∀ i : Fin 43, (W i.val).length = 43 ∧ safeWeights (W i.val))
    (x : SeedVector) : ‖seedMultiplier W x‖ ≤ 2^32*‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  exact rowValue_bound (hw i).1 (hw i).2 x

theorem multiplier_model (h : seedGood s) (hw : w.length = 43) (hs : safeWeights w) :
    JetModels (seedPoint s) (jetDot w (jetY (jetParam s))) (fun z => rowValue w (seedMap z)) := by
  simp_rw [rowValue_coeffs hw]
  exact h.family.dot hs

theorem checkCount_spec (p : ℕ → Bool) (n : ℕ) :
    checkCount p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [checkCount]
  | succ n ih =>
    rw [checkCount,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨he,hs⟩ i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|ht
      · exact he
      exact hs i ht
    exact fun h => ⟨h n (Nat.lt_succ_self _),fun _ hi => h _ (hi.trans (Nat.lt_succ_self _))⟩

end
end StructureCompetition.PencilSelection
