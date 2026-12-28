module

public import StructureCompetition.BinaryForms.Criticality

/-! The full first-order condition is equivalent to admitting a finite signed contact balance. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {S : Finset ℝ}

theorem FirstOrder.zero (h : FirstOrder d P) (hq : Form d Q)
    (he : ∀ s∈contacts d P, traceForm d Q s=0) : pair d P Q=0 := by
  apply le_antisymm (h.2.2 Q hq (by
    intro s hs
    rw [he s hs,mul_zero]))
  have hv := h.2.2 _ (hq.scale (-1)) (by
    intro s hs
    rw [trace_scale,he s hs,mul_zero,mul_zero])
  simpa only [pair_scale_right,neg_one_mul,neg_nonpos] using hv

theorem FirstOrder.finite (h : FirstOrder d P) (hn : Nonconstant d P) : Balanced d P := by
  obtain ⟨hf,hc⟩ := contact_count h.1 h.2.1.le hn
  let S := hf.toFinset
  have hs (t) : t∈S ↔ t∈contacts d P := hf.mem_toFinset
  have hl : S.card≤d+1 :=
    Nat.le_succ_of_le ((Set.ncard_eq_toFinset_card _ hf).symm.trans_le hc)
  obtain ⟨B,hb,he⟩ := signed_cardinals (fun t ht => (hs t).mp ht) hl
  let w := fun s => pair d P (B s)
  have hw (s) (_ : s∈S) : 0≤w s := by
    have hv := h.2.2 _ ((hb s).scale (-1)) (by
      intro t ht
      rw [trace_scale,he t ((hs t).mpr ht)]
      split
      · linarith only [Active.square ht.2]
      simp)
    simpa only [w,pair_scale_right,neg_one_mul,neg_nonpos] using hv
  refine ⟨_,w,support_of_nonneg h.2.1 (fun t ht => (hs t).mp ht) hw
    (eq_of_pair h.1 (mixture_form _ _ _) (fun Q hq => ?_))⟩
  let L := ∑ s∈S, (traceForm d P s*traceForm d Q s) • B s
  have hl' : Form d L := natDegree_sum_le_of_forall_le _ _ (fun s _ => (hb s).scale _)
  have hz := h.zero (hq.sub hl') (by
    intro t ht
    have he' := (hs t).mpr ht
    unfold L
    rw [trace_sub,sub_eq_zero,trace_sum,Finset.sum_eq_single_of_mem t he',trace_scale,
      he t he',ite_eq_left rfl]
    · linarith only [congrArg (fun z => z*traceForm d Q t) (Active.square ht.2)]
    intro s _ hne
    rw [trace_scale,he t he',ite_eq_right hne.symm,mul_zero])
  rw [pair_sub_right,sub_eq_zero,pair_comm d P L] at hz
  rw [hz,mixture_pair]
  unfold L
  rw [pair_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [pair_scale,pair_comm d (B s) P]
  unfold w
  ring

theorem FirstOrder.balanced (h : FirstOrder d P) : Balanced d P := by
  by_cases hn : Nonconstant d P
  · exact h.finite hn
  obtain ⟨n,he⟩ := (Nat.even_or_odd d).resolve_right
    (fun ho => hn (odd_nonconstant h.1 (spectral_unit_ne h.2.1) ho))
  rw [←two_mul] at he
  subst d
  have he := constant_even h.1 hn
  have hu := h.2.1
  rw [he,spectral_scale,radial_spectral,mul_one] at hu
  rw [he]
  exact ⟨_,_,(radial_support (Nat.lt_succ_self (2*n))).signed hu⟩

theorem critical_iff : CriticalPoint d P ↔ Balanced d P := by
  refine ⟨fun h => h.first.balanced,?_⟩
  rintro ⟨_,_,h⟩
  exact h.critical

theorem first_iff : FirstOrder d P ↔ Balanced d P :=
  ⟨FirstOrder.balanced,fun h => (critical_iff.mpr h).first⟩

theorem supporting_iff : Supporting d P ↔ Balanced d P :=
  ⟨fun h => h.first.balanced,fun h => (first_iff.mpr h).supporting⟩

end
end StructureCompetition.BinaryForms
