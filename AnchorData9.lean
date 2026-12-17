module

public import FastAnchor

@[expose] public section

namespace IE28

def quotient9 : Fin 9 → ℚ := ![32369541120, 221376996819, 795597382152, 2019701623419, 4116604255560, 7287481589145, 11927842248176, 19322029997273, 34558596366336]
def scale9 : ℚ := (9/802816)
def anchorRows9 : Fin 10 → Fin 8 → ℚ := ![
  ![(1/4), (115/448), (5/16), (41719/100352), (241333/401408), (43595641/44957696), (168224681/89915392), (1079270903131/201410478080)],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![(-1/4), (-365/448), (-515/168), (-4298243/301056), (-34091795/401408), (-90721082969/134873088), (-2110306358161/269746176), (-319326050952664381/1812694302720)],
  ![(-1/2), (-35/16), (-95/8), (-10619/128), (-383531/512), (-9216307/1024), (-647338027/4096), (-1749158006549/327680)],
  ![(-3/4), (-1845/448), (-3295/112), (-27621161/100352), (-1339461003/401408), (-7249371608485/134873088), (-340443721818005/269746176), (-11446008824762372069/201410478080)],
  ![(-1), (-185/28), (-2465/42), (-405109/588), (-16441137/1568), (-6973435897/32928), (-410023857767/65856), (-4845773691153023/13829760)],
  ![(-5/4), (-4325/448), (-2875/28), (-145570625/100352), (-10664301875/401408), (-29006776521875/44957696), (-2048775647546875/89915392), (-61978791655234140625/40282095616)],
  ![(-3/2), (-1485/112), (-1315/8), (-17030311/6272), (-1458455715/25088), (-434495752207/263424), (-286635587330359/4214784), (-4214817504256083149/786759680)],
  ![(-7/4), (-1115/64), (-11845/48), (-28672907/6144), (-936815611/8192), (-486536865041/131072), (-45876667960833/262144), (-11894051368681084141/754974720)],
  ![(-2), (-155/7), (-2470/7), (-368362/49), (-10166329/49), (-10403002045/1372), (-137998055410/343), (-489120583463804/12005)]]
def anchorResiduals9 : Fin 10 → ℚ := ![(-362880), 0, (55811171782388439/401408), (200791204750269/32), (17812709277508993329/200704), (9555580235354535/14), (1441644242069872265625/401408), (6529189122756565479/448), (100237793567556561021/2048), (6973456364696915424/49)]

/- Use the same per-node exact Hessenberg checker as AnchorData10. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check9_0 :
    checkHessAnchor (Fin.cons 1 (anchorRows9 0)) 0 (anchorResiduals9 0) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check9_1 :
    checkHessAnchor (Fin.cons 1 (anchorRows9 1)) 1 (anchorResiduals9 1) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check9_2 :
    checkHessAnchor (Fin.cons 1 (anchorRows9 2)) 2 (anchorResiduals9 2) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check9_3 :
    checkHessAnchor (Fin.cons 1 (anchorRows9 3)) 3 (anchorResiduals9 3) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check9_4 :
    checkHessAnchor (Fin.cons 1 (anchorRows9 4)) 4 (anchorResiduals9 4) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check9_5 :
    checkHessAnchor (Fin.cons 1 (anchorRows9 5)) 5 (anchorResiduals9 5) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check9_6 :
    checkHessAnchor (Fin.cons 1 (anchorRows9 6)) 6 (anchorResiduals9 6) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check9_7 :
    checkHessAnchor (Fin.cons 1 (anchorRows9 7)) 7 (anchorResiduals9 7) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check9_8 :
    checkHessAnchor (Fin.cons 1 (anchorRows9 8)) 8 (anchorResiduals9 8) := by
  unfold checkHessAnchor
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem check9_9 :
    checkHessAnchor (Fin.cons 1 (anchorRows9 9)) 9 (anchorResiduals9 9) := by
  unfold checkHessAnchor
  decide +kernel

theorem checkedData9 : ∀ j : Fin 10,
    checkAnchor (Fin.cons 1 (anchorRows9 j)) (j.val : ℚ) (anchorResiduals9 j) := by
  intro j
  apply checkHessAnchor_sound
  fin_cases j
  · exact check9_0
  · exact check9_1
  · exact check9_2
  · exact check9_3
  · exact check9_4
  · exact check9_5
  · exact check9_6
  · exact check9_7
  · exact check9_8
  · exact check9_9

theorem quotientData9 : (∀ i : Fin 9, 0 < quotient9 i) ∧ scale9 ≠ 0 ∧
    ∀ j : Fin 10, anchorResiduals9 j =
      scale9 * (((j.val : ℚ)-1) * ∑ i : Fin 9, quotient9 i * (j.val : ℚ)^i.val) := by
  decide +kernel

#print axioms IE28.checkedData9
#print axioms IE28.quotientData9

end IE28
