module

public import PairBSmooth.Lower

/-! PAIR-CHARTS. All old readout coefficients can be kept fixed during a correction of the visible data. -/
@[expose] public section
namespace MultiplicationBudget.PairBSmooth
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open PairB PairBReal PairPrefix PairBBound PairLaurent
open MeanPair (Smooth)

abbrev Extra := Auxiliary × ℝ × PairPrefix.Coeff 4

def render (v : Data × Extra) : Ordinary :=
  PairBReal.output v.1 v.2.1 v.2.2.1 (fromVec 4 v.2.2.2)

def oldD (u : Ordinary) := partner u - T (dataB u).1
def offset (u : Ordinary) := (oldD u).coeff 8
def low (u : Ordinary) := oldD u - C (offset u)*H (dataB u).1
def oldG (u : Ordinary) := corrected (compute u) (partner u)-PairBReal.core (dataB u).1

def extra (u : Ordinary) : Extra :=
  (residualAux (dataB u).1 (oldG u),offset u,vec 4 (low u))

variable {u : Ordinary}

lemma normalized_heads (h : regular u) : Head 20 (compute u) ∧ Head 12 (partner u) :=
  ⟨normal_head (by decide) (fromVec_cap _ _) h.1,normal_head (by decide) (fromVec_cap _ _) h.2⟩

lemma corrected_fits (h : regular u) :
    Fits (dataB u) (corrected (compute u) (partner u)) (partner u) := by
  obtain ⟨hg,hd⟩ := normalized_heads h
  exact recover_fits (corrected_head hg _) hd (corrected_passes ..)

lemma low_mem (h : regular u) : low u ∈ E := by
  have hd : oldD u ∈ U (dataB u).1 := (corrected_fits h).2
  obtain ⟨v,hv,c,he⟩ := splitRow hd
  have hh : v.natDegree ≤ 4 := grow_E.cap _ hv
  rw [low,offset,he,smul_eq_C_mul,coeff_add,coeff_C_mul,(H_head _).top,
    coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by decide : 4 < 8))]
  simpa using hv

lemma render_lift (h : regular u) {z : Data} (hz : criterion z) :
    render (z,extra u) ∈ closure (joint 20 12 Pair) := by
  change output z _ _ (fromVec 4 (vec 4 (low u))) ∈ _
  rw [fromVec_vec (show (low u).natDegree ≤ 4 from grow_E.cap _ (low_mem h))]
  exact rendered_limit hz _ _ (low_mem h)

lemma render_exact (h : regular u) :
    render (dataB u,extra u) =
      (vec 20 (corrected (compute u) (partner u)),vec 12 (partner u)) := by
  have hi := (corrected_fits h).1
  rw [completed,←sub_sub] at hi
  have he : (oldG u).natDegree ≤ 16 ∧ (oldG u).coeff 15 = 0 := by
    obtain ⟨a,ha⟩ := aux_exists hi
    have hr := realized_range (dataB u).1 (dataB u).2 a
    rw [ha,add_sub_cancel] at hr
    exact hr
  have hr := restore_exact (dataB u).1 he.1 he.2
  rw [show restoreRows (dataB u).1 (oldG u) = (dataB u).2 from restore_unique hi] at hr
  rw [render,extra,PairBReal.output,primary,completed,add_assoc,hr,oldG,add_sub_cancel,
    fromVec_vec (show (low u).natDegree ≤ 4 from grow_E.cap _ (low_mem h)),
    secondary,low,add_sub_cancel,oldD,add_sub_cancel]

end
end MultiplicationBudget.PairBSmooth
