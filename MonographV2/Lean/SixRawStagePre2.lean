import SixRawStageData
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
theorem raw_Tprior_check : Array.ofFn (fun i:Fin 13=>rawTauProd rawLit_H rawLit_L i.val)=rawLit_Tprior:=by decide +kernel
theorem raw_gh_check : rn 0-rawLit_Tprior[8]! = rawLit_gh:=by decide +kernel
theorem raw_A_check : rn 1-rawLit_Tprior[6]!-rawLit_gh=rawLit_A:=by decide +kernel
theorem raw_B_check : rn 9-rawLit_Tprior[5]!-rn 8*rawLit_gh=rawLit_B:=by decide +kernel
theorem raw_Tfirst_check : rawAddScaled6 rawLit_Tprior (#[0,0]++rawLit_L) rawLit_A=rawLit_Tfirst:=by decide +kernel
theorem raw_Tsecond_check : rawAddScaled6 rawLit_Tfirst (Array.ofFn (fun i:Fin 6=>rawTauProd rawLit_L #[0,1] i.val)) rawLit_B=rawLit_Tsecond:=by decide +kernel
theorem raw_T_check : rawLit_Tsecond.set! 3 (rawLit_Tsecond[3]!-rn 5*rawLit_h)=rawLit_T:=by decide +kernel
theorem raw_G_check : ((((rawAddScaled6 rawLit_T rawLit_H rawLit_gh).set! 0 (rn 4)).set! 1 (rn 10)).set! 2 (rn 3)).set! 4 (rn 2)=rawLit_G:=by decide +kernel

end
end ChapterSixVolume
