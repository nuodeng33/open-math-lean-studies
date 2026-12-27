import SecondPoleLinkPeakExtraAlphaValuesBQ

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 60000
namespace ChartBQ

def qF0 : Table := [
    (0,-14522889377214),
    (32,7127320236876),
    (1024,1459098335592),
    (1056,1601151287040),
    (2048,595588671792),
    (2080,7101399600),
    (3072,-34086718080),
    (32768,-12481989104952),
    (32800,4978386007272),
    (33792,1071752658192),
    (65536,-1413783808128),
    (65568,-818506415232)]

def qF1 : Table := [
    (0,-23570562323673),
    (32,-1081957206834),
    (1024,-6506227288080),
    (1056,1336569256944),
    (2048,130533213960),
    (2080,-85216795200),
    (3072,-34086718080),
    (32768,-20526957911664),
    (32800,2523683941632),
    (33792,-2952335925432),
    (33824,-475295910264),
    (34816,110781833760),
    (34848,-25565038560),
    (65536,-4762219143168)]

def qF2 : Table := [
    (0,3920767189479),
    (32,-4247624119122),
    (1024,-904622889240),
    (1056,-762387025824),
    (2048,-103210000632),
    (2080,11362239360),
    (3072,5681119680),
    (32768,3126718796760),
    (32800,-3443004937692),
    (33792,-1035423270648),
    (65536,706891904064),
    (65568,-148819348224)]

def qF3 : Table := [
    (0,2526115276032),
    (32,-206299178352),
    (1024,601139603376),
    (1056,1435980932352),
    (2048,145821391344),
    (3072,-11362239360),
    (32768,-491376426192),
    (32800,-1225805352912),
    (33792,-499546941552),
    (65536,148819348224)]

def qF4 : Table := [
    (0,5241398621328),
    (32,127905961680),
    (1024,2259993989808),
    (1056,612641723184),
    (2048,-75274835760),
    (2080,8521679520),
    (32768,712313082216),
    (32800,-749320412328),
    (65536,520867718784)]

def qF5 : Table := [
    (0,-994456978788),
    (32,725410766340),
    (1024,-261357006672),
    (1056,-151403251032),
    (2048,8048252880),
    (32768,-83803821480),
    (32800,299379920184),
    (65536,-74409674112)]

def qF6 : Table := [
    (0,-1229169451869),
    (32,-7284374207208),
    (1024,-1041015691251),
    (1056,10678104019026),
    (2048,5013253818288),
    (2080,1338469756704),
    (3072,192589447176),
    (3104,68173436160),
    (4096,17043359040),
    (32768,785829646008),
    (32800,-17078786321472),
    (33792,-4323840906168),
    (33824,5457953918016),
    (34816,2730772257912),
    (34848,526425987384),
    (35840,-110781833760),
    (35872,25565038560),
    (65536,3869303053824),
    (65568,-4911038491392)]

def qF7 : Table := [
    (0,12467032297176),
    (32,-6518568040272),
    (1024,-3471036257952),
    (1056,-192197689056),
    (2048,-265692676608),
    (2080,-75274835760),
    (32768,30353241558564),
    (32800,-181697649336),
    (33792,801225784080),
    (33824,-1582684278480),
    (34816,-152689070736),
    (35840,17043359040),
    (65536,17966915366112),
    (98304,3571664357376)]

def qF8 : Table := [
    (0,-282321528465),
    (1024,-245076104736),
    (2048,-277673703696),
    (3072,17043359040),
    (32768,-724986166248),
    (65536,-148819348224)]

def qF9 : Table := [
    (0,-835830845817),
    (32,104840478918),
    (1024,-3036954916944),
    (1056,-1670806532016),
    (2048,-232268925816),
    (2080,11362239360),
    (3072,5681119680),
    (32768,-3252437214552),
    (32800,529506882432),
    (33792,-2447291871576),
    (33824,-454209753096),
    (34816,66753156240),
    (65536,-2409981178536),
    (65568,749320412328),
    (98304,-1116145111680)]

def qF10 : Table := [
    (0,1305933278031),
    (32,-696091315194),
    (1024,2145267168768),
    (1056,1253217598848),
    (2048,210920547456),
    (2080,-21304198800),
    (3072,-17043359040),
    (32768,2167354045512),
    (32800,1012817212848),
    (33792,3106269811944),
    (65536,-892916089344),
    (65568,446458044672)]

theorem checkF : (merge (merge (merge (times z0 qF0) (times z1 qF1)) (merge (times z2 qF2) (merge (times z3 qF3) (times z4 qF4)))) (merge (merge (times z5 qF5) (merge (times z6 qF6) (times z7 qF7))) (merge (times z8 qF8) (merge (times z9 qF9) (times z10 qF10)))))=[(1,4675491072)] := by decide +kernel

variable {K : Type} [Field K] [CharZero K]

theorem resultF (z : Point K) (h : Data z) : z.x=0 := by
  have h0 := zero_times z z0 qF0 (by decide +kernel) (by decide +kernel) h.e0
  have h1 := zero_times z z1 qF1 (by decide +kernel) (by decide +kernel) h.e1
  have h2 := zero_times z z2 qF2 (by decide +kernel) (by decide +kernel) h.e2
  have h3 := zero_times z z3 qF3 (by decide +kernel) (by decide +kernel) h.e3
  have h4 := zero_times z z4 qF4 (by decide +kernel) (by decide +kernel) h.e4
  have h5 := zero_times z z5 qF5 (by decide +kernel) (by decide +kernel) h.e5
  have h6 := zero_times z z6 qF6 (by decide +kernel) (by decide +kernel) h.e6
  have h7 := zero_times z z7 qF7 (by decide +kernel) (by decide +kernel) h.e7
  have h8 := zero_times z z8 qF8 (by decide +kernel) (by decide +kernel) h.e8
  have h9 := zero_times z z9 qF9 (by decide +kernel) (by decide +kernel) h.e9
  have h10 := zero_times z z10 qF10 (by decide +kernel) (by decide +kernel) h.e10
  have m := (fold_zero z (fold_zero z (fold_zero z h0 h1) (fold_zero z h2 (fold_zero z h3 h4))) (fold_zero z (fold_zero z h5 (fold_zero z h6 h7)) (fold_zero z h8 (fold_zero z h9 h10))))
  rw [checkF] at m
  norm_num [value,word] at m
  exact m

#print axioms qF0
#print axioms qF1
#print axioms qF2
#print axioms qF3
#print axioms qF4
#print axioms qF5
#print axioms qF6
#print axioms qF7
#print axioms qF8
#print axioms qF9
#print axioms qF10
#print axioms checkF
#print axioms resultF

end ChartBQ
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
