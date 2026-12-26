import SegmentTransfer.Assembly

/-! The direct coefficient controls on the cell gaps and the top interval
supply exactly the residual after solving on all occupied coordinates. -/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
open Polynomial Circuit Segment TemplateCore TemplateVerify
noncomputable section

variable {m : ℕ} {i : Fin 8} {spec : TemplateSpec}

def directCtrl (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (y : ℕ → ℝ) : Ctrl m i spec
  | .gap row l j => y (cellStart m i row l + rowTotalLoad m i row + j.val)
  | .top d => y d.val
  | _ => 0

lemma direct_final (cert : TemplateCert i) (a b : ℝ) (y : ℕ → ℝ)
    (c : Fin (S m)) (l : Fin (M m i)) :
    tangent (finalSide m i cert.spec a b c l) (directCtrl m i cert.spec y) = 0 := by
  let v := directCtrl m i cert.spec y
  have hc : tangent (chainReg m i cert.spec a b (stop m) c l) v = 0 :=
    tangent_chainReg_zero_of_lt cert.wf (v := v)
      rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      _ le_rfl (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl) c l
  rw [finalSide,tangent_add,tangent_add,hc,zero_add,diag_zero _ _ _ (fun _ => rfl),add_zero,tan_sum]
  exact Finset.sum_eq_zero fun _ _ => tangent_smul_X_eq_zero _ rfl

lemma direct_free (spec : TemplateSpec) (a b : ℝ) (y : ℕ → ℝ)
    (c : Fin (S m)) (l : Fin (M m i)) :
    tangent (freeSide m i spec a b c l) (directCtrl m i spec y) = 0 := by
  rw [freeSide,tangent_add,tan_sum,tan_sum]
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (add_zero (0 : ℝ[X]))
  · exact Finset.sum_eq_zero fun _ _ => tangent_smul_X_eq_zero _ rfl
  · refine Finset.sum_eq_zero fun _ _ => ?_
    split_ifs
    · exact tangent_smul_X_eq_zero _ rfl
    · exact tan_zero _

lemma direct_out (cert : TemplateCert i) {a b η : ℝ}
    (p : CircuitData m i cert.spec a b η) (y : ℕ → ℝ) :
    tangent p.poly (directCtrl m i cert.spec y) =
      (∑ row, ∑ l, gapPart (directCtrl m i cert.spec y) row l) +
        topPart (directCtrl m i cert.spec y) := by
  rw [p.poly_tan _ rfl]
  simp only [direct_final cert,direct_free,mul_zero,Finset.sum_const_zero,zero_add]
  rfl

lemma gap_coeff (spec : TemplateSpec) (y : ℕ → ℝ) (d : ℕ)
    (row : Fin (rows m)) (l : Fin (M m i)) [Decidable (InGap m i d row l)] :
    (gapPart (directCtrl m i spec y) row l).coeff d =
      if InGap m i d row l then y d else 0 := by
  rw [gapPart,coeff_gap_term_single]
  have ha : (l.val+1)*rowLength m i = l.val*rowLength m i + rowLength m i := by ring
  by_cases hg : InGap m i d row l
  · rw [ite_eq_left hg]
    unfold InGap cellStart at hg
    rw [dite_eq_left (by omega)]
    simp only [directCtrl,cellStart,Nat.add_sub_of_le hg.1]
  · rw [ite_eq_right hg]
    unfold InGap cellStart at hg
    rw [dite_eq_right (by omega)]

lemma direct_cover (h : Setup m i) (cert : TemplateCert i) {a b η : ℝ}
    (p : CircuitData m i cert.spec a b η) (y : ℕ → ℝ)
    (hy : ∀ s : Slot (ownerWidth m i), y (position (startPos m i) (ownerWidth m i) s) = 0)
    (d : ℕ) (hd : d ≤ R m i) : (tangent p.poly (directCtrl m i cert.spec y)).coeff d = y d := by
  classical
  rw [direct_out cert,coeff_add,topPart,coeff_top_term (topStart_le h) _ d hd]
  simp only [finsetSum_coeff,gap_coeff]
  by_cases hg : ∃ row l, InGap m i d row l
  · obtain ⟨row,l,hg⟩ := hg
    have ht : ¬free m i + rows m * H m i ≤ d := not_le_of_gt (gap_lt_top hg)
    rw [ite_eq_right ht,add_zero,Finset.sum_eq_single row]
    · rw [Finset.sum_eq_single l]
      · exact ite_eq_left hg
      · intro t _ hne
        exact ite_eq_right (fun hx => hne (unique_gap hx hg).2)
      · simp
    · intro u _ hne
      exact Finset.sum_eq_zero fun t _ => ite_eq_right (fun hx => hne (unique_gap hx hg).1)
    · simp
  · have h0 : (∑ row : Fin (rows m), ∑ l : Fin (M m i),
        if InGap m i d row l then y d else 0) = 0 :=
      Finset.sum_eq_zero fun row _ => Finset.sum_eq_zero fun l _ =>
        ite_eq_right (fun hh => hg ⟨row,l,hh⟩)
    rw [h0,zero_add]
    by_cases ht : free m i + rows m * H m i ≤ d
    · rw [ite_eq_left ht];rfl
    · rw [ite_eq_right ht]
      obtain ⟨s,hs⟩ := (row_or_gap h d (lt_of_not_ge ht)).resolve_right hg
      exact (hs ▸ hy s).symm

lemma complete_rank (h : Setup m i) (cert : TemplateCert i) {a b η : ℝ}
    (p : CircuitData m i cert.spec a b η)
    (hoc : ∀ y : ℕ → ℝ, ∃ v : Ctrl m i cert.spec, v .eps = 0 ∧
        ∀ s : Slot (ownerWidth m i),
          (tangent p.poly v).coeff (position (startPos m i) (ownerWidth m i) s) =
            y (position (startPos m i) (ownerWidth m i) s)) :
    Full (ParamIdx.eps : ParamIdx m i cert.spec) (coefficients (R m i) p.poly) := by
  apply full_of_tangent_surj
  intro q _
  obtain ⟨v,hv,he⟩ := hoc q.coeff
  let y := fun d => q.coeff d - (tangent p.poly v).coeff d
  have hy : ∀ s : Slot (ownerWidth m i), y (position (startPos m i) (ownerWidth m i) s) = 0 :=
    fun s => sub_eq_zero.mpr (he s).symm
  refine ⟨v + directCtrl m i cert.spec y,by simp [directCtrl,hv],fun j => ?_⟩
  rw [tangent_add_dir,coeff_add,direct_cover h cert p y hy _ (Nat.le_of_lt_succ j.isLt)]
  unfold y
  ring

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
open Circuit Segment TemplateCore TemplateVerify

/-- A checked template yields an actual scheduled program with full
coefficient derivative, including the top coefficient. -/
theorem full_of_cert {m : ℕ} {i : Fin 8} (cert : TemplateCert i) (h : Setup m i)
    (hdeg : TemplateDegOK i cert.spec) (hd : depth m ≤ S m) :
    ∃ (a b η : ℝ) (p : CircuitData m i cert.spec a b η), η ≠ 0 ∧
      Full (ParamIdx.eps : ParamIdx m i cert.spec) (coefficients (R m i) p.poly) := by
  obtain ⟨a,b,η,hη,hocc⟩ := RankLift.occupied_surj h cert
  obtain ⟨p⟩ := build_circuit h cert.wf hdeg cert.N_eq cert.u_eq hd a b η hη
  exact ⟨a,b,η,p,hη,RankLift.complete_rank h cert p (hocc p)⟩

end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
