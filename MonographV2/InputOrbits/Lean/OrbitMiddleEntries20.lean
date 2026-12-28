import OrbitMiddleModel20

namespace MF25.FullOrbit.Degree20
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.style.longLine false

def A : Square 21 K := rows [
    1,
    94998263044473152371086365528452696538890369,
    71537420531645289932028650611777432329453825,
    107922216515255434298056502521854222292631937,
    77521432219336468471248801313316727521804801,
    118833607726989784079416477932691425713341057,
    118882536828045264574423911976668496757588737,
    21328795204221264336365206801254250913219457,
    110836584081081695569630036308290587979678721,
    138258480020081951704460393833531564495225985,
    2810838717772661296661538236115485114041601,
    103666265667179527246482863563286611495290241,
    133409272253047036041885808446626629350508033,
    35762913601554116436669626962631595761141377,
    104099811369427144629882669253379128867407617,
    55917474610517003383801941977768754980177793,
    83674562803231123682724219295218494201497601,
    19722937663268296368538463753985355997890689,
    50462456386555505627311954800707605308459265,
    52664802311595259108100399922353628435614081,
    13580723998477728335087941988437059138243073]
def B : Square 21 K := cols [
    39481181694365330914744888479321383910089473,
    64322698553018895828129132598037481836956160,
    95491620917329516483419526582682673130160896,
    135673518059105095029764013845407372235253376,
    24632934888734571432746080211274671829175552,
    121361849822854003971798488445640457692900736,
    49539636519849112214956066490262913891336704,
    43879987633766714470295025799495949315377920,
    53781086588862357702762396419362318588563840,
    117908742047252228801185759394216293682274688,
    68812522998828481766898686762008966029140480,
    117547827003722018956308682623714822205202432,
    53623869372115445997929102904519349634505856,
    43273987923708884216276835074648850681406720,
    48787061689924805536877673796058235519522432,
    121567980752723294087279311567227709547110400,
    23882551141854006455104609095356399059278976,
    135844822489561771445381170174618372919108736,
    95273790467895326916217760660830308346323456,
    64741815903395613701457535213119612153546880,
    39063372789612596468170131341494242860204672]

private theorem eval_0 : ∀ j : Fin 21, residues 0 j = A 0 j := by decide +kernel
private theorem eval_1 : ∀ j : Fin 21, residues 1 j = A 1 j := by decide +kernel
private theorem eval_2 : ∀ j : Fin 21, residues 2 j = A 2 j := by decide +kernel
private theorem eval_3 : ∀ j : Fin 21, residues 3 j = A 3 j := by decide +kernel
private theorem eval_4 : ∀ j : Fin 21, residues 4 j = A 4 j := by decide +kernel
private theorem eval_5 : ∀ j : Fin 21, residues 5 j = A 5 j := by decide +kernel
private theorem eval_6 : ∀ j : Fin 21, residues 6 j = A 6 j := by decide +kernel
private theorem eval_7 : ∀ j : Fin 21, residues 7 j = A 7 j := by decide +kernel
private theorem eval_8 : ∀ j : Fin 21, residues 8 j = A 8 j := by decide +kernel
private theorem eval_9 : ∀ j : Fin 21, residues 9 j = A 9 j := by decide +kernel
private theorem eval_10 : ∀ j : Fin 21, residues 10 j = A 10 j := by decide +kernel
private theorem eval_11 : ∀ j : Fin 21, residues 11 j = A 11 j := by decide +kernel
private theorem eval_12 : ∀ j : Fin 21, residues 12 j = A 12 j := by decide +kernel
private theorem eval_13 : ∀ j : Fin 21, residues 13 j = A 13 j := by decide +kernel
private theorem eval_14 : ∀ j : Fin 21, residues 14 j = A 14 j := by decide +kernel
private theorem eval_15 : ∀ j : Fin 21, residues 15 j = A 15 j := by decide +kernel
private theorem eval_16 : ∀ j : Fin 21, residues 16 j = A 16 j := by decide +kernel
private theorem eval_17 : ∀ j : Fin 21, residues 17 j = A 17 j := by decide +kernel
private theorem eval_18 : ∀ j : Fin 21, residues 18 j = A 18 j := by decide +kernel
private theorem eval_19 : ∀ j : Fin 21, residues 19 j = A 19 j := by decide +kernel
private theorem eval_20 : ∀ j : Fin 21, residues 20 j = A 20 j := by decide +kernel

theorem eval_table : residues = A := by
  ext i j
  fin_cases i
  · exact eval_0 j
  · exact eval_1 j
  · exact eval_2 j
  · exact eval_3 j
  · exact eval_4 j
  · exact eval_5 j
  · exact eval_6 j
  · exact eval_7 j
  · exact eval_8 j
  · exact eval_9 j
  · exact eval_10 j
  · exact eval_11 j
  · exact eval_12 j
  · exact eval_13 j
  · exact eval_14 j
  · exact eval_15 j
  · exact eval_16 j
  · exact eval_17 j
  · exact eval_18 j
  · exact eval_19 j
  · exact eval_20 j
#print axioms eval_table
end
end MF25.FullOrbit.Degree20
