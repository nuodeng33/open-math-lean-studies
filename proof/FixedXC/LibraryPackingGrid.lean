module

public import FixedXC.MenuProfile
import Mathlib.Analysis.Convex.Combination

/-! Integer combinations of an independent family in a convex set.
Their separation is uniform, and their total weights grow at most linearly. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Library.Packing

variable {n s q : ℕ} {K : Set (Fin n → ℝ)}

private theorem frame (hr : Set.finrank ℝ K = s) :
    ∃ v : Fin s → Fin n → ℝ, (∀ i, v i ∈ K) ∧ LinearIndependent ℝ v := by
  obtain ⟨B, hB, hspan, hli⟩ := exists_linearIndependent ℝ K
  let _ := hli.finite
  let _ := Fintype.ofFinite B
  have hcard : Fintype.card B = s := by
    rw [← finrank_span_eq_card hli, Subtype.range_coe, hspan]
    exact hr
  let e := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨_, fun i ↦ hB (e i).property, hli.comp e e.injective⟩

private def weights (a : Fin s → Fin q) (i : Fin s) : ℝ := ((a i).val : ℝ) + 1

private theorem unit_gap {a b : Fin s → Fin q} (hne : a ≠ b) :
    1 ≤ dist (weights a) (weights b) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine le_trans ?_ (dist_le_pi_dist (weights a) (weights b) i)
  rw [Real.dist_eq, weights, weights]
  rcases lt_or_gt_of_ne hi with h | h
  · have h' : ((a i).val : ℝ) + 1 ≤ (b i).val := by exact_mod_cast (show (a i).val + 1 ≤ (b i).val from h)
    exact le_trans (by linarith only [h']) (neg_le_abs _)
  · have h' : ((b i).val : ℝ) + 1 ≤ (a i).val := by exact_mod_cast (show (b i).val + 1 ≤ (a i).val from h)
    exact le_trans (by linarith only [h']) (le_abs_self _)

/-- A grid of q^s separated points, each a dilation of a point of K by at most s*q. -/
theorem grid (hv : Convex ℝ K) (hr : Set.finrank ℝ K = s) (hs : 0 < s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℕ,
      ∃ (x : (Fin s → Fin q) → Fin n → ℝ) (t : (Fin s → Fin q) → ℝ),
        (∀ a, x a ∈ K ∧ 0 < t a ∧ t a ≤ (s : ℝ) * q) ∧
        ∀ a b, a ≠ b → ε ≤ dist (t a • x a) (t b • x b) := by
  obtain ⟨v, hK, hli⟩ := frame hr
  let F := Fintype.linearCombination ℝ v
  obtain ⟨C, hC, hF⟩ := F.injective_iff_antilipschitz.mp hli.fintypeLinearCombination_injective
  have hpos : 0 < ((C⁻¹ : NNReal) : ℝ) := NNReal.coe_pos.mpr (inv_pos.mpr hC)
  refine ⟨_, hpos, fun q ↦ ?_⟩
  let t (a : Fin s → Fin q) := ∑ i, weights a i
  let x (a : Fin s → Fin q) := Finset.univ.centerMass (weights a) v
  have hw (a : Fin s → Fin q) (i) : 0 < weights a i := by unfold weights; positivity
  have ht (a) : 0 < t a :=
    Finset.sum_pos (fun i _ ↦ hw a i) ⟨⟨0,hs⟩, Finset.mem_univ _⟩
  have he (a) : t a • x a = F (weights a) := by
    unfold x Finset.centerMass
    rw [smul_inv_smul₀ (ht a).ne', Fintype.linearCombination_apply]
  refine ⟨x, t, fun a ↦ ⟨hv.centerMass_mem (fun i _ ↦ (hw a i).le) (ht a)
    (fun i _ ↦ hK i), ht a, ?_⟩, fun a b h ↦ ?_⟩
  · have hq (i) : weights a i ≤ (q : ℝ) := by
      unfold weights
      exact_mod_cast (a i).isLt
    simpa using Finset.sum_le_card_nsmul Finset.univ (weights a) (q : ℝ) (fun i _ ↦ hq i)
  · rw [he, he]
    exact (le_mul_of_one_le_right hpos.le (unit_gap h)).trans (hF.mul_le_dist _ _)

end FixedXC.Library.Packing
