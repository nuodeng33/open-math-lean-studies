import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

namespace MF25.AUniformPencil

open Set

/-- The perturbation vanishes at both endpoints for every real parameter. -/
theorem uniform_lift {a b : ℝ} (hab : a < b) (D s Q U : ℝ → ℝ)
    (hd : ContinuousOn D (Icc a b)) (hs : ContinuousOn s (Icc a b))
    (hq : ContinuousOn Q (Icc a b)) (hu : ContinuousOn U (Icc a b))
    (hda : 0 < D a) (hdb : D b < 0) (hqa : Q a = 0) (hsb : s b = 0)
    (hneg : ∀ x ∈ Ioo a b, s x < 0 ∧ Q x < 0) (μ ε : ℝ) (hε : ε < 0) :
    ∃ x ∈ Ioo a b, D x + 2*μ*U x*(s x)^2*Q x = 0 ∧ 0 < ε*s x*(Q x)^2 := by
  let F := fun x => D x + 2*μ*U x*(s x)^2*Q x
  have hf : ContinuousOn F (Icc a b) :=
    hd.add (((continuousOn_const.mul hu).mul (hs.pow 2)).mul hq)
  have ha : 0 < F a := by simpa [F, hqa] using hda
  have hb : F b < 0 := by simpa [F, hsb] using hdb
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Ioo' hab.le hf ⟨hb, ha⟩
  obtain ⟨hsx, hqx⟩ := hneg x hx
  exact ⟨x, hx, hzero, mul_pos (mul_pos_of_neg_of_neg hε hsx) (sq_pos_of_ne_zero hqx.ne)⟩

private theorem compact_zeros {l r : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc l r)) :
    IsCompact {x ∈ Icc l r | f x = 0} :=
  isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hf continuousOn_const)
    (fun _ h => h.1)

/-- Extremal zeros are taken on the full closed interval. No finiteness
or simplicity assumption on either zero set is needed. -/
theorem negative_interval {l m r : ℝ} (hl : l < m) (hr : m < r) (q s : ℝ → ℝ)
    (hq : ContinuousOn q (Icc l r)) (hs : ContinuousOn s (Icc l r))
    (hql : 0 < q l) (hqr : ∀ x ∈ Icc m r, q x < 0)
    (hsl : ∀ x ∈ Icc l m, s x < 0) (hsr : 0 < s r) :
    ∃ a ∈ Ioo l m, ∃ b ∈ Ioo m r,
      IsGreatest {x ∈ Icc l r | q x = 0} a ∧ IsLeast {x ∈ Icc l r | s x = 0} b ∧
      ∀ x ∈ Ioo a b, s x < 0 ∧ q x < 0 := by
  have hlr := hl.trans hr
  have hqR := hqr r (right_mem_Icc.mpr hr.le)
  have hsL := hsl l (left_mem_Icc.mpr hl.le)
  obtain ⟨a, ha⟩ := (compact_zeros hq).exists_isGreatest
    (intermediate_value_Ioo' hlr.le hq ⟨hqR, hql⟩ |>.imp fun x hx =>
      ⟨Ioo_subset_Icc_self hx.1, hx.2⟩)
  obtain ⟨b, hb⟩ := (compact_zeros hs).exists_isLeast
    (intermediate_value_Ioo hlr.le hs ⟨hsL, hsr⟩ |>.imp fun x hx =>
      ⟨Ioo_subset_Icc_self hx.1, hx.2⟩)
  have hal : l < a := ha.1.1.1.lt_of_ne (by intro h; exact hql.ne (h ▸ ha.1.2.symm))
  have hbr : b < r := hb.1.1.2.lt_of_ne (by intro h; exact hsr.ne (h ▸ hb.1.2.symm))
  have ham : a < m := lt_of_not_ge fun h => (hqr a ⟨h, ha.1.1.2⟩).ne ha.1.2
  have hmb : m < b := lt_of_not_ge fun h => (hsl b ⟨hb.1.1.1, h⟩).ne hb.1.2
  refine ⟨a, ⟨hal, ham⟩, b, ⟨hmb, hbr⟩, ha, hb, ?_⟩
  rintro x ⟨hax, hxb⟩
  have hlx := hal.trans hax
  have hxr := hxb.trans hbr
  constructor
  · by_contra! h
    have sub : Icc l x ⊆ Icc l r := Icc_subset_Icc le_rfl hxr.le
    obtain ⟨y, hy, hz⟩ := intermediate_value_Icc hlx.le (hs.mono sub) ⟨hsL.le, h⟩
    exact hxb.not_ge ((hb.2 ⟨sub hy, hz⟩).trans hy.2)
  · by_contra! h
    have sub : Icc x r ⊆ Icc l r := Icc_subset_Icc hlx.le le_rfl
    obtain ⟨y, hy, hz⟩ := intermediate_value_Icc' hxr.le (hq.mono sub) ⟨hqR.le, h⟩
    exact hax.not_ge (hy.1.trans (ha.2 ⟨sub hy, hz⟩))

#print axioms uniform_lift
#print axioms compact_zeros
#print axioms negative_interval

end MF25.AUniformPencil
