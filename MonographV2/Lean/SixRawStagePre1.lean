import SixRawStageData
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
theorem rawInput_checked : ∀ i:Fin 38,RawOnly.input sixTauOps i.val=rn i.val:=by decide +kernel
theorem raw_d_check : RawOnly.rat (g:=sixTauOps) (-3)*RawOnly.rat (1/2)=rawLit_d:=by decide +kernel
theorem raw_e_check : (1-3*rn 8)*RawOnly.rat (1/2)=rawLit_e:=by decide +kernel
theorem raw_z_check : rn 8+rn 12*RawOnly.rat (1/3)-rawLit_e=rawLit_z:=by decide +kernel
theorem raw_h_check : rawLit_z-rawLit_e-rn 8*rawLit_d+2*rawLit_d*rawLit_e=rawLit_h:=by decide +kernel
theorem raw_H_check : (#[0,0,0,rawLit_z,0,rn 8,1,0,1]:Array TauRaw)=rawLit_H:=by decide +kernel
theorem raw_L_check : (#[0,rawLit_e,rawLit_d,0,1]:Array TauRaw)=rawLit_L:=by decide +kernel
theorem raw_Y_check :
    let Y:Array TauRaw:=((Array.replicate 33 0).set! 32 1).set! 29 1
    let Y:=Y.set! 27 (rn 12)
    let slots:Array ℕ:=#[28,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,3]
    (List.range 24).foldl (fun Y i=>Y.set! slots[i]! (RawOnly.input sixTauOps (12+(i+1)))) Y=rawLit_Y:=by decide +kernel

end
end ChapterSixVolume
