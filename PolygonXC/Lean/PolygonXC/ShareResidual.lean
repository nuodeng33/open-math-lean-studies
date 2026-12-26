module

public import PolygonXC.Frame
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Five nonnegative generators for a block residual

For a slope between the two chosen supporting slopes, first interpolate their slacks.
The desired slack differs by a constant. A positive difference contributes a multiple of
the all-ones column. A negative difference is retained in the interpolation as a deficit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Share

variable {I : Type} [LinearOrder I] (p : Axis I) {L R v w : I}

def blend (L R : I) (z c : ℝ) (v : I) : ℝ :=
  (1 - z) * p.d v L + z * p.d v R - c

lemma blend_of_line (hLR : L < R) (l : Lines p.x p.y)
    (ha : p.s L ≤ l.1.1) (hb : l.1.1 ≤ p.s R) :
    ∃ z c t : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ 0 ≤ c ∧ 0 ≤ t ∧
      (∀ i, 0 ≤ blend p L R z c i) ∧
      ∀ i, lowerSlack p.x p.y i l = blend p L R z c i + t := by
  have hpos := sub_pos.mpr (p.ms hLR)
  let z := (l.1.1 - p.s L) / (p.s R - p.s L)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr ha) hpos.le
  have hz' : z ≤ 1 := (div_le_one hpos).mpr (sub_le_sub hb le_rfl)
  have hs : l.1.1 = (1 - z) * p.s L + z * p.s R := by
    have hprod : z * (p.s R - p.s L) = l.1.1 - p.s L := div_mul_cancel₀ _ hpos.ne'
    linarith only [hprod]
  let t := l.1.2 - ((1 - z) * (p.s L * p.x L - p.y L) + z * (p.s R * p.x R - p.y R))
  have heq (i : I) : lowerSlack p.x p.y i l = blend p L R z 0 i + t := by
    change p.y i - l.1.1 * p.x i + l.1.2 = _
    rw [hs]
    unfold t blend Axis.d
    ring
  rcases le_total 0 t with ht | ht
  · refine ⟨z, 0, t, hz, hz', le_rfl, ht, fun i ↦ ?_, heq⟩
    rw [blend, sub_zero]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz') (p.nn i L)) (mul_nonneg hz (p.nn i R))
  · have heq' (i : I) : lowerSlack p.x p.y i l = blend p L R z (-t) i := by
      rw [heq]
      simp [blend]
    refine ⟨z, -t, 0, hz, hz', neg_nonneg.mpr ht, le_rfl, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [← heq']
      exact l.2 i
    · rw [add_zero, heq']

/-- The same five coefficients are used on every row of the dictionary for this block. -/
def weights (L R : I) (z c : ℝ) : Fin 5 → ℝ :=
  ![1 - z, z, c, blend p L R z c L, blend p L R z c R]

private lemma nn5 {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) : ∀ k, 0 ≤ ![a, b, c, d, e] k := by
  intro k
  fin_cases k
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he

lemma weights_nn {z c : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hc : 0 ≤ c)
    (hnn : ∀ i, 0 ≤ blend p L R z c i) : ∀ k, 0 ≤ weights p L R z c k :=
  nn5 (sub_nonneg.mpr hz') hz hc (hnn L) (hnn R)

/-- If endpoint comparisons hold for a row and its local representative, the residual is
a nonnegative row paired with the five line-dependent coefficients. The row is chosen
before either the interpolation parameter or the deficit. -/
lemma residual_row (hw : L ≤ w) (hw' : w ≤ R) {δ : ℝ} (hδ : 0 ≤ δ)
    (hside : 1 ≤ δ ∨ v ≤ L ∨ R ≤ v)
    (hL : δ * p.d w L ≤ p.d v L) (hR : δ * p.d w R ≤ p.d v R) :
    ∃ a : Fin 5 → ℝ, (∀ k, 0 ≤ a k) ∧ ∀ z c : ℝ,
      blend p L R z c v - δ * blend p L R z c w = ∑ k, a k * weights p L R z c k := by
  let a := p.d v L - δ * p.d w L
  let b := p.d v R - δ * p.d w R
  have ha : 0 ≤ a := sub_nonneg.mpr hL
  have hb : 0 ≤ b := sub_nonneg.mpr hR
  by_cases h : 1 ≤ δ
  · refine ⟨![a, b, δ - 1, 0, 0], nn5 ha hb (sub_nonneg.mpr h) le_rfl le_rfl,
      fun z c ↦ ?_⟩
    simp [Fin.sum_univ_five, weights, blend, a, b]
    ring
  have hs := sub_nonneg.mpr (p.ms.monotone (hw.trans hw'))
  have hd := sub_nonneg.mpr (le_of_not_ge h)
  rcases hside.resolve_left h with hv | hv
  · let e := (p.s R - p.s L) * ((p.x L - p.x v) + δ * (p.x w - p.x L))
    have he : 0 ≤ e := mul_nonneg hs (add_nonneg (sub_nonneg.mpr (p.mx.monotone hv))
      (mul_nonneg hδ (sub_nonneg.mpr (p.mx.monotone hw))))
    refine ⟨![a, a + e, 0, 1 - δ, 0], nn5 ha (add_nonneg ha he) le_rfl hd le_rfl,
      fun z c ↦ ?_⟩
    simp [Fin.sum_univ_five, weights, blend, a, e, Axis.d]
    ring
  · let e := (p.s R - p.s L) * ((p.x v - p.x R) + δ * (p.x R - p.x w))
    have he : 0 ≤ e := mul_nonneg hs (add_nonneg (sub_nonneg.mpr (p.mx.monotone hv))
      (mul_nonneg hδ (sub_nonneg.mpr (p.mx.monotone hw'))))
    refine ⟨![b + e, b, 0, 0, 1 - δ], nn5 (add_nonneg hb he) hb le_rfl le_rfl hd,
      fun z c ↦ ?_⟩
    simp [Fin.sum_univ_five, weights, blend, b, e, Axis.d]
    ring

end PolygonXC.Share
