import SixRawStagePre1
import SixRawStagePre2
import SixRawStageFConnect
import SixRawStagePost1
import SixRawStagePost2
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
theorem rawInput_nat (i:ℕ) (hi:i<38):RawOnly.input sixTauOps i=rn i:=rawInput_checked ⟨i,hi⟩

theorem raw_F_fold_explicit :
    (List.range 20).foldl (fun F p=>let i:=32-p; F.set! (i-12) (rawLit_Y[i]!-rawTauProd F rawLit_G i))
      (Array.replicate 21 (0:TauRaw))=rawLit_Fstages[20]!:=raw_F_fold 20 (by decide)

theorem rawTauProd_refold (A B:Array TauRaw) (i:ℕ):
    rawProduct6 (rn 11) (rn 37) A B i=rawTauProd A B i:=rfl

theorem rawTauResid_refold (J D:Array TauRaw) (w wh:TauRaw) (i:ℕ):
    (rawLit_Fstages[20]!)[i]!-rawTauProd J D i-(if i≤12 then w*rawLit_T[i]! else 0)-
      (if i≤8 then wh*rawLit_H[i]! else 0)=rawTauResid J D w wh i:=rfl

theorem sixTauRaw_equals_stages : sixTauRaw=rawLit_result:=by
  -- Rewrite *only* prior checked finite stage identities. Do not unfold
  -- rawBin, findOp or the large literal arrays in this proof.
  simp only [sixTauRaw,rawInput_nat 0 (by decide),rawInput_nat 1 (by decide),
    rawInput_nat 2 (by decide),rawInput_nat 3 (by decide),rawInput_nat 4 (by decide),
    rawInput_nat 5 (by decide),rawInput_nat 6 (by decide),rawInput_nat 7 (by decide),
    rawInput_nat 8 (by decide),rawInput_nat 9 (by decide),rawInput_nat 10 (by decide),
    rawInput_nat 11 (by decide),rawInput_nat 12 (by decide),rawInput_nat 37 (by decide),
    raw_Y_check,raw_d_check,raw_e_check,raw_z_check,raw_h_check,raw_H_check,raw_L_check,
    rawTauProd_refold,raw_Tprior_check,raw_gh_check,raw_A_check,raw_B_check,raw_Tfirst_check,raw_Tsecond_check,raw_T_check,
    raw_G_check,raw_F_fold_explicit,raw_W_check,raw_a_check,raw_c_check,raw_out_check,
    raw_J0_check,raw_D0_check,rawTauResid_refold,raw_p_check,raw_J1_check,raw_D1_check,raw_D2_check,
    raw_w_check,raw_J2_check,raw_J3_check,raw_wh_check,raw_result_check]

theorem sixTauRaw_checked_end_ids :
    sixTauRaw.map RawOnly.code=sixTauEnds.map (fun i=>some (RawSymbol.node i)):=by
  rw [sixTauRaw_equals_stages]
  exact raw_final_id_check

end
end ChapterSixVolume
