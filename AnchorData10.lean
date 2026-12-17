module

public import FastAnchor

@[expose] public section

namespace IE28

def quotient10 : Fin 10 → ℚ := ![345585963663360, 2646014414261695, 10545972787444595, 29352020992145805, 64667201577125641, 121478585999542256, 205476927762683976, 328958527927619056, 529760151879607568, 952342272000000000]
def scale10 : ℚ := (-5/476171136)
def anchorRows10 : Fin 11 → Fin 9 → ℚ := ![
  ![(2/9), (143/648), (440/1701), (642455/1959552), (19554733/44089920), (28745602237/44442639360), (104854046099/99995938560), (46808120259505/23039064244224), (12732765256894001/2177191571079168)],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![(-2/9), (-451/648), (-4169/1701), (-20299169/1959552), (-87870497/1632960), (-15599887929461/44442639360), (-301177353341491/99995938560), (-53746847174693563/1422164459520), (-2003159988925243808495/2177191571079168)],
  ![(-4/9), (-605/324), (-2299/243), (-4188547/69984), (-742704281/1574640), (-264884383313/56687040), (-15481040745401/255091680), (-33702334333507763/29386561536), (-82934705930523853769/1983592903680)],
  ![(-2/3), (-253/72), (-1474/63), (-14374547/72576), (-1140773227/544320), (-1697901916007/60963840), (-66425851343401/137168640), (-30658339238725517/2508226560), (-328296023726092792777/553063956480)],
  ![(-8/9), (-913/162), (-11330/243), (-8661785/17496), (-862971197/131220), (-3107108299141/28343520), (-38074009235933/15943230), (-46172717399389405/612220032), (-113450875368883288973/24794911296)],
  ![(-10/9), (-5335/648), (-138655/1701), (-2040769225/1959552), (-20973053233/1259712), (-2966703244358029/8888527872), (-174753605064681467/19999187712), (-7633943121176753573951/23039064244224), (-52499921347189911113076415/2177191571079168)],
  ![(-4/3), (-407/36), (-913/7), (-35348863/18144), (-4954685791/136080), (-1624865410157/1905120), (-447115575288503/17146080), (-3799442375028996949/3292047360), (-677236623358861492201/6913299456)],
  ![(-14/9), (-9625/648), (-47564/243), (-936944063/279936), (-150313572343/2099520), (-1740370912259243/906992640), (-136931137447142533/2040733440), (-532092519963331691573/156728328192), (-10449898412558588782021069/31737486458880)],
  ![(-16/9), (-1529/81), (-475948/1701), (-82511528/15309), (-89454994838/688905), (-340146906219109/86802030), (-60250295980404244/390609135), (-123492158853266429237/14061928860), (-1273064994271485953765623/1328852277270)],
  ![(-2), (-187/8), (-385), (-3167615/384), (-212180221/960), (-37971004071/5120), (-3738261315217/11520), (-2018382765590455/98304), (-366921352533096713/147456)]]
def anchorResiduals10 : Fin 11 → ℚ := ![3628800, 0, (-1709199211869562612645/238085568), (-688261527346771490455/1417176), (-166177109597994409205/18144), (-46792756810902787823950/531441), (-44124661502214900803019925/79361856), (-1705765433529284224745/648), (-85910698945525801194023155/8503056), (-13661512611818115087988160/413343), (-6101628516504690764175/64)]

/-! Check each row independently so the kernel does not retain an entire
132-determinant reduction in a single expression. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check10_0 :
    checkHessAnchor (Fin.cons 1 (anchorRows10 0)) 0 (anchorResiduals10 0) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check10_1 :
    checkHessAnchor (Fin.cons 1 (anchorRows10 1)) 1 (anchorResiduals10 1) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check10_2 :
    checkHessAnchor (Fin.cons 1 (anchorRows10 2)) 2 (anchorResiduals10 2) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check10_3 :
    checkHessAnchor (Fin.cons 1 (anchorRows10 3)) 3 (anchorResiduals10 3) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check10_4 :
    checkHessAnchor (Fin.cons 1 (anchorRows10 4)) 4 (anchorResiduals10 4) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check10_5 :
    checkHessAnchor (Fin.cons 1 (anchorRows10 5)) 5 (anchorResiduals10 5) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check10_6 :
    checkHessAnchor (Fin.cons 1 (anchorRows10 6)) 6 (anchorResiduals10 6) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check10_7 :
    checkHessAnchor (Fin.cons 1 (anchorRows10 7)) 7 (anchorResiduals10 7) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check10_8 :
    checkHessAnchor (Fin.cons 1 (anchorRows10 8)) 8 (anchorResiduals10 8) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check10_9 :
    checkHessAnchor (Fin.cons 1 (anchorRows10 9)) 9 (anchorResiduals10 9) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check10_10 :
    checkHessAnchor (Fin.cons 1 (anchorRows10 10)) 10 (anchorResiduals10 10) := by
  unfold checkHessAnchor
  decide +kernel

theorem checkedData10 : ∀ j : Fin 11,
    checkAnchor (Fin.cons 1 (anchorRows10 j)) (j.val : ℚ) (anchorResiduals10 j) := by
  intro j
  apply checkHessAnchor_sound
  fin_cases j
  · exact check10_0
  · exact check10_1
  · exact check10_2
  · exact check10_3
  · exact check10_4
  · exact check10_5
  · exact check10_6
  · exact check10_7
  · exact check10_8
  · exact check10_9
  · exact check10_10

theorem quotientData10 : (∀ i : Fin 10, 0 < quotient10 i) ∧ scale10 ≠ 0 ∧
    ∀ j : Fin 11, anchorResiduals10 j =
      scale10 * (((j.val : ℚ)-1) * ∑ i : Fin 10, quotient10 i * (j.val : ℚ)^i.val) := by
  decide +kernel

#print axioms IE28.checkedData10
#print axioms IE28.quotientData10

end IE28
