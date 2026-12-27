module

public import PolygonXC.Solution
public import PolygonXC.LowerChain
public import PolygonXC.LowerEF
import Mathlib.Tactic.FinCases

/-!
# Matching-order lower examples for the original polygon predicate

The determinant of every ordered triple on a strict lower chain has the same nonzero
sign. Reversing the cyclic order if necessary gives the exact oriented-angle predicate
used in the original statement.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped EuclideanGeometry
open EuclideanGeometry PolygonExtensionComplexity

namespace PolygonXC

variable {n : ℕ}

private def axes : Module.Basis (Fin 2) ℝ ℝ² := PiLp.basisFun 2 ℝ (Fin 2)

private def ori : Orientation ℝ ℝ² (Fin 2) := Module.Oriented.positiveOrientation

private lemma in_axes (v : ℝ²) : v = v 0 • axes 0 + v 1 • axes 1 := by
  ext j
  fin_cases j <;> simp [axes]

private lemma axes_sign : (ori.oangle (axes 0) (axes 1)).sign ≠ 0 := by
  rw [Real.Angle.sign_ne_zero_iff, ori.oangle_ne_zero_and_ne_pi_iff_linearIndependent]
  have he : ![axes 0, axes 1] = (axes : Fin 2 → ℝ²) := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact axes.linearIndependent

private lemma angle_det (u v : ℝ²) :
    (ori.oangle u v).sign =
      SignType.sign (u 0 * v 1 - u 1 * v 0) * (ori.oangle (axes 0) (axes 1)).sign := by
  calc
    _ = (ori.oangle (u 0 • axes 0 + u 1 • axes 1) (v 0 • axes 0 + v 1 • axes 1)).sign :=
      congrArg₂ (fun x y ↦ (ori.oangle x y).sign) (in_axes u) (in_axes v)
    _ = _ := ori.oangle_sign_smul_add_smul_smul_add_smul _ _ _ _ _ _

private lemma rev_neg {i j : Fin n} (hi : 0 < i.val) (hij : i < j) : -j < -i := by
  change (-j).val < (-i).val
  rw [Fin.val_neg', Fin.val_neg', Nat.mod_eq_of_lt (by omega : n - j.val < n),
    Nat.mod_eq_of_lt (by omega : n - i.val < n)]
  omega

private lemma constant_turns (p : Fin n → ℝ²) (s : SignType) (hs : s ≠ 0)
    (h : ∀ i j k, i < j → j < k → (∡ (p i) (p j) (p k)).sign = s) :
    IsConvexPolygon p := by
  by_cases hpos : s = 1
  · exact Or.inl (fun i j k hij hjk ↦ (h i j k hij hjk).trans hpos)
  have hneg : -s = 1 := by cases s <;> simp_all
  right
  intro i j k hij hjk
  have hkj : -k < -j := rev_neg (by omega) hjk
  by_cases hi : 0 < i.val
  · rw [← oangle_swap₁₃_sign, h _ _ _ hkj (rev_neg hi hij), hneg]
  · have hik : -i < -k := by
      change (-i).val < (-k).val
      rw [Fin.val_neg', Fin.val_neg', Nat.mod_eq_of_lt (by omega : n - k.val < n),
        show i.val = 0 by omega, Nat.sub_zero, Nat.mod_self]
      omega
    rw [← oangle_swap₂₃_sign, h _ _ _ hik hkj, hneg]

/-- The closing edge causes no exception in the original ordered-triple definition. -/
theorem chain_isConvexPolygon (p : Fin n → ℝ²)
    (hc : Chain (fun i ↦ p i 0) (fun i ↦ p i 1)) : IsConvexPolygon p := by
  have hnegate (s : SignType) (hs : s ≠ 0) : -s ≠ 0 := by cases s <;> simp_all
  refine constant_turns p _ (hnegate _ axes_sign) ?_
  intro i j k hij hjk
  have hneg : (p i - p j) 0 * (p k - p j) 1 - (p i - p j) 1 * (p k - p j) 0 < 0 := by
    simp only [PiLp.sub_apply]
    linarith only [hc.turn i j k hij hjk]
  change (ori.oangle (p i - p j) (p k - p j)).sign = _
  rw [angle_det, sign_eq_neg_one_iff.mpr hneg]
  simp

theorem parabola_isConvexPolygon {t : Fin n → ℝ} (h : StrictMono t) :
    IsConvexPolygon (parabolaPoint ∘ t) :=
  chain_isConvexPolygon _ (parabola_chain h)

/-- For every size the lower examples satisfy the same predicate and use the same
extension-complexity definition as the original upper-bound theorem. -/
theorem polygon_xc_lower_exists (n : ℕ) :
    ∃ p : Fin n → ℝ², IsConvexPolygon p ∧
      4 * n ≤ (extensionComplexity (convexHull ℝ (Set.range p)) + 3) ^ 2 := by
  obtain ⟨t, ht, hi⟩ := increasing_independent_exists n
  exact ⟨parabolaPoint ∘ t, parabola_isConvexPolygon ht, parabola_xc_lower t hi⟩

end PolygonXC
