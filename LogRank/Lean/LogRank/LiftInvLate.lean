module

public import LogRank.FastInvInverse
public import LogRank.SquareSlotFixed

/-! A short silent window and a large pairing force a later read on the same projection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Jet Matrix Square Compression

variable {X Z : Type} [Fintype Z] {s d k : ℕ} {η : ℝ} {p v : Key Z d → ℝ}

theorem late_read (z : X → Z → ℝ) (x : X)
    (hd : 1 ≤ d) (hkd : k + k = d) (hsk : s ≤ k)
    (hp : en p ≤ 1) (hv : en v ≤ 1) (hc : central v)
    (hz : p (empty Z d) = 0) (hs : DegreeLE p s) (he : 0 < η)
    (hr : Cost (hankel v - Jet.F z x * hankel v) (η ^ 2))
    (hgap : Fast.radix d ^ (60 * d) * η < |p ⬝ᵥ v| ^ 4)
    (hw : ∀ t ≤ s, ∀ H : Op Z d, Moment.Contractive H →
      en (Square.read (Jet.F z x * H) (concat p p) t) < η ^ 2) :
    ∃ t, s < t ∧ t ≤ s + s ∧ ∃ H : Op Z d, Moment.Contractive H ∧ Jet.F z x * H = H ∧
      η ^ 2 * (1 + Angle.mass H) < en (Square.read H (concat p p) t) := by
  by_contra! h
  have hk : DegreeLE p k := fun w hlen => hs w (hsk.trans_lt hlen)
  apply hgap.not_ge
  refine Fast.inverse hd hp hv hc hz hk hkd he (F_contractive z x) hr ?_
  intro t _ _ H hH
  rcases le_or_gt t s with ht | ht
  · exact (hw t ht H hH).le.trans
      (le_mul_of_one_le_right (sq_nonneg η) (le_add_of_nonneg_right (Angle.mass_nn H)))
  rcases le_or_gt t (s + s) with ht' | ht'
  · have heq : Jet.F z x * (Jet.F z x * H) = Jet.F z x * H := by
      rw [← Matrix.mul_assoc, F_idem]
    have hm : Angle.mass (Jet.F z x * H) ≤ Angle.mass H := by
      simpa only [one_mul] using (cost_one (F_contractive z x)).frobenius H
    exact (h t ht ht' _ (projected_short (F_contractive z x) hH) heq).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hm _) (sq_nonneg η))
  have hz' : ∀ i, (Jet.F (d := d) z x * H) (empty Z d) i = 0 :=
    fun i => F_empty z x (H.col i)
  rw [read_degree _ hz' _ (fun w hlen => hs.concat hs w (ht'.trans_le hlen)), en, zero_dotProduct]
  exact mul_nonneg (sq_nonneg η) (add_nonneg zero_le_one (Angle.mass_nn H))

structure InverseGap (z : X → Z → ℝ) (x : X) (s : ℕ) (C η : ℝ)
    (p v : Key Z d → ℝ) : Prop where
  accuracy : 0 < η
  small : η ≤ 1
  energy : en p ≤ 1
  moment : en v ≤ 1
  symmetric : central v
  empty_coeff : p (empty Z d) = 0
  degree : DegreeLE p s
  error : Cost (hankel v - Jet.F z x * hankel v) (η ^ 2)
  price : C * η < |p ⬝ᵥ v| ^ 4
  watch : ∀ t ≤ s, ∀ H : Op Z d, Moment.Contractive H →
    (∀ i, H.col i ∈ positive z x) → en (Square.read H (concat p p) t) < η ^ 2
  short : ∀ t ≤ s, ∀ H : Op Z d, Moment.Contractive H →
    en (Square.read (Jet.F z x * H) (concat p p) t) < η ^ 2
  late : ∃ t, s < t ∧ t ≤ s + s ∧ ∃ H : Op Z d, Moment.Contractive H ∧ Jet.F z x * H = H ∧
    η ^ 2 * (1 + Angle.mass H) < en (Square.read H (concat p p) t)

end LogRank.NilTest
