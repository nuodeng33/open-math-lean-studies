module
public import StructureCompetition.Physical45.FiveWitnessData
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Marks45
noncomputable section
set_option maxHeartbeats 800000 in
theorem markRow0 {k v : ℝ} (hk : k^3=alpha5) (hv : marks5 v=0) :
 arm (shared5 k) (scaled k (markData v)) v 0 = quintic k 0+v*(sextic k 0-quintic k 0) := by
 apply sub_eq_zero.mp
 calc _ = ((0:ℝ))*(k^3-alpha5)+(0)*marks5 v := by
        rw [arm_0]
        first | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];done) | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];ring)
      _=0 := by rw [hk,hv];ring
set_option maxHeartbeats 800000 in
theorem markRow1 {k v : ℝ} (hk : k^3=alpha5) (hv : marks5 v=0) :
 arm (shared5 k) (scaled k (markData v)) v 1 = quintic k 1+v*(sextic k 1-quintic k 1) := by
 apply sub_eq_zero.mp
 calc _ = ((0:ℝ))*(k^3-alpha5)+(0)*marks5 v := by
        rw [arm_1]
        first | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];done) | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];ring)
      _=0 := by rw [hk,hv];ring
set_option maxHeartbeats 800000 in
theorem markRow2 {k v : ℝ} (hk : k^3=alpha5) (hv : marks5 v=0) :
 arm (shared5 k) (scaled k (markData v)) v 2 = quintic k 2+v*(sextic k 2-quintic k 2) := by
 apply sub_eq_zero.mp
 calc _ = ((0:ℝ))*(k^3-alpha5)+(((-28276883073331148757194740775118288518037628100106976239283849121823926655241039848852297693200548595270971038369233518747/125956996253426391875495075486582259931137783593144992138974588084380602555998662953409416381023432712883087337622531250:ℝ)+(12062473709566874038197786079819891309070309297784827321240280348937702254509213051444813277022192521946671333022363414752/12595699625342639187549507548658225993113778359314499213897458808438060255599866295340941638102343271288308733762253125:ℝ)*v+(-246327377218131438347396104555965723884293352174582579669570750855978111728013685320314049396870792401874323680824611016/22672259325616750537589113587584806787604801046766098585015425855188508460079759331613694948584217888318955720772055625:ℝ)*v^2+(-10280345880334662146974903913092306092408324878274756394401952501119487093463836869703644059313367734877606552505998158848/4534451865123350107517822717516961357520960209353219717003085171037701692015951866322738989716843577663791144154411125:ℝ)*v^3+(153104576513352476739551423164757705505205354689426394658435742931329547282001189590267110497892333297181804823249798144/100765597002741113500396060389265807944910226874515993711179670467504482044798930362727533104818746170306469870098025:ℝ)*v^4))*marks5 v := by
        rw [arm_2]
        first | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];done) | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];ring)
      _=0 := by rw [hk,hv];ring
set_option maxHeartbeats 800000 in
theorem markRow3 {k v : ℝ} (hk : k^3=alpha5) (hv : marks5 v=0) :
 arm (shared5 k) (scaled k (markData v)) v 3 = quintic k 3+v*(sextic k 3-quintic k 3) := by
 apply sub_eq_zero.mp
 calc _ = ((0:ℝ))*(k^3-alpha5)+(((-1849448427674489636182769961211955293065971439220736/87958516079127316071345069412624214711976382984467:ℝ)))*marks5 v := by
        rw [arm_3]
        first | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];done) | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];ring)
      _=0 := by rw [hk,hv];ring
set_option maxHeartbeats 800000 in
theorem markRow4 {k v : ℝ} (hk : k^3=alpha5) (hv : marks5 v=0) :
 arm (shared5 k) (scaled k (markData v)) v 4 = quintic k 4+v*(sextic k 4-quintic k 4) := by
 apply sub_eq_zero.mp
 calc _ = ((0:ℝ))*(k^3-alpha5)+(((2552278226423557305361888947239589438113829323260949115211072/30114620585766476189658045093283043200462416611659005268665:ℝ)))*marks5 v := by
        rw [arm_4]
        first | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];done) | (norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5];ring)
      _=0 := by rw [hk,hv];ring
set_option maxHeartbeats 800000 in
theorem markRow5 {k v : ℝ} (hk : k^3=alpha5) (hv : marks5 v=0) :
 arm (shared5 k) (scaled k (markData v)) v 5 = quintic k 5+v*(sextic k 5-quintic k 5) := by
 apply sub_eq_zero.mp
 calc _ = ((0:ℝ))*(k^3-alpha5)+(0)*marks5 v := by
        rw [arm_5]
        norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5]
      _=0 := by rw [hk,hv];ring
set_option maxHeartbeats 800000 in
theorem markRow6 {k v : ℝ} (hk : k^3=alpha5) (hv : marks5 v=0) :
 arm (shared5 k) (scaled k (markData v)) v 6 = quintic k 6+v*(sextic k 6-quintic k 6) := by
 apply sub_eq_zero.mp
 calc _ = ((0:ℝ))*(k^3-alpha5)+(0)*marks5 v := by
        rw [arm_6]
        norm_num [scaled,shared5,markData,sextic,quintic,marks5,alpha5]
      _=0 := by rw [hk,hv];ring
end
end StructureCompetition.Physical45.Radial

