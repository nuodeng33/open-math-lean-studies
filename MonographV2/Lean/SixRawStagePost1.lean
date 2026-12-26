import SixRawStageData
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
theorem raw_W_check : Array.ofFn (fun i:Fin 13=>rawLit_Y[i.val]!-rawTauProd rawLit_Fstages[20]! rawLit_G i.val)=rawLit_W:=by decide +kernel
theorem raw_a_check : rawLit_W[12]! = rawLit_a:=by decide +kernel
theorem raw_c_check : rawLit_W[8]!-rawLit_a*rawLit_T[8]! = rawLit_c:=by decide +kernel
theorem raw_out_check: (#[11,10,9,7,6,5,3]:Array ℕ).map (fun i=>rawLit_W[i]!-rawLit_a*rawLit_T[i]!-(if i≤8 then rawLit_c*rawLit_H[i]! else 0))=rawLit_out:=by decide +kernel
theorem raw_J0_check:rawAddScaled6 rawLit_T rawLit_L (rn 7)=rawLit_J0:=by decide +kernel
theorem raw_D0_check:rawAddScaled6 rawLit_H rawLit_L (rn 6)=rawLit_D0:=by decide +kernel

end
end ChapterSixVolume
