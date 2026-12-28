module
public import StructureCompetition.Physical45.FiveWitnessData
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Marks45
noncomputable section
set_option maxHeartbeats 800000 in
theorem markRow12 {k v : ℝ} (hk : k^3=alpha5) (hv : marks5 v=0) :
 arm (shared5 k) (scaled k (markData v)) v 12 = quintic k 12+v*(sextic k 12-quintic k 12) := by
 apply sub_eq_zero.mp
 calc _ = ((0:ℝ))*(k^3-alpha5)+(0)*marks5 v := by
        rw [arm_12]
        first | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];done) | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];ring)
      _=0 := by rw [hk,hv];ring
set_option maxHeartbeats 800000 in
theorem markRow13 {k v : ℝ} (hk : k^3=alpha5) (hv : marks5 v=0) :
 arm (shared5 k) (scaled k (markData v)) v 13 = quintic k 13+v*(sextic k 13-quintic k 13) := by
 apply sub_eq_zero.mp
 calc _ = ((0:ℝ))*(k^3-alpha5)+(((78560136396080636909850203874262624424025437265751741522328928639826271983855274689718646617036339689371107859568638512203761397286122097916786674587568/80030645467698958773017393984775661659765651474774295641630883834853703283072552155047097724451145798829950400549582017132236485257851926932310734375:ℝ)+(-13489498779808702839121259645074967845122600520858176222986413449822278567378720396219632427101295084879466468073604240417682375396891807001196700616192/5335376364513263918201159598985044110651043431651619709442058922323580218871503477003139848296743053255330026703305467808815765683856795128820715625:ℝ)*v+(-10999641220777720778291694492293700909640818621898500975222566959586212135309221647972671885551333907990814039195775518028307138476289856022147600158464/9603677456123875052762087278173079399171878176972915476995706060182444393968706258605651726934137495859594048065949842055868378230942231231877288125:ℝ)*v^2+(16246411343867592053985815779716685823240660763024197416653972902776402223304702745255978791500870952796813213572861115482948031445708274974516247953408/1920735491224775010552417455634615879834375635394583095399141212036488878793741251721130345386827499171918809613189968411173675646188446246375457625:ℝ)*v^3+(-683070161405284082912644281058809932620835913391274311498233825267726342975977460228223565721816270188818079177547682960682916821448578403418543849472/128049032748318334036827830375641058655625042359638873026609414135765925252916083448075356359121833278127920640879331227411578376412563083091697175:ℝ)*v^4)*k^1)*marks5 v := by
        rw [arm_13]
        first | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];done) | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];ring)
      _=0 := by rw [hk,hv];ring
set_option maxHeartbeats 800000 in
theorem markRow14 {k v : ℝ} (hk : k^3=alpha5) (hv : marks5 v=0) :
 arm (shared5 k) (scaled k (markData v)) v 14 = quintic k 14+v*(sextic k 14-quintic k 14) := by
 apply sub_eq_zero.mp
 calc _ = ((0:ℝ))*(k^3-alpha5)+(((-1472897319323203134500648064066553981040697017176178768473679926391319065052153466895328368/12756165967653605243818173978279673832108361592662668301188382544714419156822944280047085:ℝ))*k^1)*marks5 v := by
        rw [arm_14]
        first | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];done) | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];ring)
      _=0 := by rw [hk,hv];ring
set_option maxHeartbeats 800000 in
theorem markRow15 {k v : ℝ} (hk : k^3=alpha5) (hv : marks5 v=0) :
 arm (shared5 k) (scaled k (markData v)) v 15 = quintic k 15+v*(sextic k 15-quintic k 15) := by
 apply sub_eq_zero.mp
 calc _ = ((0:ℝ))*(k^3-alpha5)+(((-2090940321084190911529049824566153007913339113389616180370948380983632367748535118409277632/12756165967653605243818173978279673832108361592662668301188382544714419156822944280047085:ℝ))*k^1)*marks5 v := by
        rw [arm_15]
        first | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];done) | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];ring)
      _=0 := by rw [hk,hv];ring
set_option maxHeartbeats 800000 in
theorem markRow16 {k v : ℝ} (hk : k^3=alpha5) (hv : marks5 v=0) :
 arm (shared5 k) (scaled k (markData v)) v 16 = quintic k 16+v*(sextic k 16-quintic k 16) := by
 apply sub_eq_zero.mp
 calc _ = ((0:ℝ))*(k^3-alpha5)+(0)*marks5 v := by
        rw [arm_16]
        first | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];done) | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];ring)
      _=0 := by rw [hk,hv];ring
set_option maxHeartbeats 800000 in
theorem markRow17 {k v : ℝ} (hk : k^3=alpha5) (hv : marks5 v=0) :
 arm (shared5 k) (scaled k (markData v)) v 17 = quintic k 17+v*(sextic k 17-quintic k 17) := by
 apply sub_eq_zero.mp
 calc _ = ((0:ℝ))*(k^3-alpha5)+(0)*marks5 v := by
        rw [arm_17]
        first | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];done) | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];ring)
      _=0 := by rw [hk,hv];ring
end
end StructureCompetition.Physical45.Radial

