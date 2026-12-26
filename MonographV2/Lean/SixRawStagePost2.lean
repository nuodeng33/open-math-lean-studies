import SixRawStageData
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
theorem raw_p_check:rawTauResid rawLit_J0 rawLit_D0 0 0 16=rawLit_p:=by decide +kernel
theorem raw_J1_check:rawAddScaled6 rawLit_J0 rawLit_H rawLit_p=rawLit_J1:=by decide +kernel
theorem raw_D1_check:rawLit_D0.set! 2 (rawLit_D0[2]!+rawTauResid rawLit_J1 rawLit_D0 0 0 14)=rawLit_D1:=by decide +kernel
theorem raw_D2_check:rawLit_D1.set! 1 (rawLit_D1[1]!+rawTauResid rawLit_J1 rawLit_D1 0 0 13)=rawLit_D2:=by decide +kernel
theorem raw_w_check:rawTauResid rawLit_J1 rawLit_D2 0 0 12=rawLit_w:=by decide +kernel
theorem raw_J2_check:rawLit_J1.set! 2 (rawLit_J1[2]!+rawTauResid rawLit_J1 rawLit_D2 rawLit_w 0 10)=rawLit_J2:=by decide +kernel
theorem raw_J3_check:rawLit_J2.set! 1 (rawLit_J2[1]!+rawTauResid rawLit_J2 rawLit_D2 rawLit_w 0 9)=rawLit_J3:=by decide +kernel
theorem raw_wh_check:rawTauResid rawLit_J3 rawLit_D2 rawLit_w 0 8=rawLit_wh:=by decide +kernel
theorem raw_result_check:rawLit_out++(#[11,7,6,5,3]:Array ℕ).map (rawTauResid rawLit_J3 rawLit_D2 rawLit_w rawLit_wh)=rawLit_result:=by decide +kernel
theorem raw_final_id_check:rawLit_result.map RawOnly.code=sixTauEnds.map (fun i=>some (RawSymbol.node i)):=by decide +kernel


end
end ChapterSixVolume
