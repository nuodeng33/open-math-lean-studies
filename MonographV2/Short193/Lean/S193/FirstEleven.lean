module
public import S193.Interface
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System193
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 180000

/- The dual-number consequence is applied in the universal quotient by
   the first eleven equations. No field or reducedness assumption occurs. -/
open MvPolynomial
noncomputable def firstIdeal : Ideal (MvPolynomial (Fin 11) (ZMod 31)) :=
  Ideal.span {g | ∃ raw ∈ orig.take 11, g = spolyToMvPoly 31 11 (unpackSPoly 2502 raw)}

theorem four_original (h : FourRows) :
    (X (10 : Fin 11) ∈ firstIdeal) ∧ (X (9 : Fin 11) ∈ firstIdeal) ∧
    (X (8 : Fin 11) ∈ firstIdeal) ∧ (X (7 : Fin 11) ∈ firstIdeal) := by
  let I := firstIdeal
  let Q := MvPolynomial (Fin 11) (ZMod 31) ⧸ I
  let x : ℕ → Q := fun i => if hi : i < 11 then Ideal.Quotient.mk I (X ⟨i,hi⟩) else 0
  have hx : (fun i : Fin 11 => x i.val) = fun i => Ideal.Quotient.mk I (X i) := by
    funext i
    simp [x, i.isLt]
  have ha : MvPolynomial.aeval (fun i : Fin 11 => Ideal.Quotient.mk I (X i)) =
      Ideal.Quotient.mkₐ (ZMod 31) I := by
    ext i
    simp
  have van : ∀ z ∈ orig.take 11, evalSPoly 11 x (unpackSPoly 2502 z)=0 := by
    intro z hz
    rw [← aeval_spolyToMvPoly (p:=31) 11 x, hx, ha]
    change Ideal.Quotient.mk I (spolyToMvPoly 31 11 (unpackSPoly 2502 z)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨z,hz,rfl⟩
  obtain ⟨hb,hw,hg,hr⟩ := original_vanishing h x van
  have ret (i : Fin 11) (hi : x i.val = 0) : X i ∈ firstIdeal := by
    have hxi := congrFun hx i
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hxi.symm.trans hi)
  exact ⟨ret 10 hb, ret 9 hw, ret 8 hg, ret 7 hr⟩
#print axioms four_original
end MultiplicationBudget.BReflection.TransferWide.System193
