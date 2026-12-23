module

public import StructureCompetition.BinaryForms.Subarcs

/-! A mean-value sample in every subinterval turns the total angular displacement into an exact sum. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d n j : ℕ} {P : ℝ[X]} {x y a : ℝ} {A : ℕ → ℂ} {B : ℂ → ℂ} {φ : ℝ → ℝ}

def edgeRate (x y : ℝ) (φ : ℝ → ℝ) (d n : ℕ) (a : ℝ) (j : ℕ) :=
  (parameterCut x y φ d n a (j+1)-parameterCut x y φ d n a j)/step (d*n)-1

theorem LiftedArc.sample_rate (h : LiftedArc d B x y a φ)
    (ha : FourierData d P A) (hb : ClosedRatio d (diskPolynomial d A) B)
    (hg : FullArc d P x y) (hn : 0<n) (hj : j<n) :
    ∃ s∈Ioo (edgeTick d n a j) (edgeTick d n a (j+1)), EdgeSlope B s (edgeRate x y φ d n a j) := by
  have hd := hb.data.positive
  obtain ⟨hl,hl'⟩ := h.cut hd hn hg.lt hj.le
  obtain ⟨hr,hr'⟩ := h.cut hd hn hg.lt (Nat.succ_le_of_lt hj)
  have hv := (h.monotone.lt_iff_lt hl hr).mp
    (hl'.trans_lt (((edge_order hd hn a) (Nat.lt_succ_self j)).trans_eq hr'.symm))
  have hi := Ioo_subset_Ioo hl.1 hr.2
  have ht (z) (hz : z∈Ioo (parameterCut x y φ d n a j) (parameterCut x y φ d n a (j+1))) :
      DifferentiableAt ℝ φ z := by
    obtain ⟨c,_,hc⟩ := h.deriv _ (hi hz)
    exact hc.differentiableAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hv h.cont.continuousOn
    (fun z hz => (ht z hz).hasDerivAt)
  obtain ⟨c,hc,hc'⟩ := h.deriv _ (hi ht)
  have hs := h.monotone
  have hz := Ioo_subset_Icc_self (hi ht)
  refine ⟨φ t,⟨hl'.symm.trans_lt (hs hl hz ht.1),(hs hz hr ht.2).trans_eq hr'⟩,?_⟩
  rw [hc'.deriv,hl',hr',edge_succ,add_sub_cancel_left] at he
  have hh := h.slope ha hb hg (hi ht) hc hc'
  rw [he,inv_div] at hh
  exact hh

theorem LiftedArc.rate_sum (h : LiftedArc d B x y a φ) (hd : 0<d) (hn : 0<n)
    (hl : x<y) :
    ∑ j∈Finset.range n, edgeRate x y φ d n a j=(y-x)/step (d*n)-n := by
  rw [show edgeRate x y φ d n a=(fun j =>
    (parameterCut x y φ d n a (j+1)-parameterCut x y φ d n a j)/step (d*n)-1) from rfl,
    Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_range_sub,h.cut_total hd hn hl,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]

end
end StructureCompetition.BinaryForms
