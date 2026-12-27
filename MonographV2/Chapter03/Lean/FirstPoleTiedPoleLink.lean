import FirstPoleTiedSlopeAU

/-! Row identities before taking residues. The sum with row two or three has four factors. -/
namespace MultiplicationBudget.BReflection.Balanced.Away
noncomputable section
set_option maxRecDepth 80000
set_option maxHeartbeats 28000000
open Sparse

def packet9 : List (IP × IP) :=
    [(eraseC.result (listOf 1 9),[(0,1)]),
      (eraseC.result (listOf 0 2),[(0,1)]),
      (M9,[(68719476736,2),(4398046511104,-1)]),(X9,[(1073741824,-1)]),(B9,[(18014398509481984,-1)]),(D9,[(1152921504606846976,-1)])]

theorem checked9 : check packet9=true := by decide +kernel

theorem split9 {K : Type} [CommRing K] (w : Fin 11 → K) (hw : w 8=1) :
    fragment 1 1 w 1 9+fragment 1 1 w 0 2 =
      sample w M9*(w 7-2*w 6)+w 5*sample w X9+w 9*sample w B9+w 10*sample w D9 := by
  have u := check_sound (vec 1 1 w) packet9 checked9
  have ha := eraseC_valid w hw
  simp only [packet9,value,Fix.result_value ha,read_piece,read_unit,read_du,read_dx,read_ds,read_dr] at u
  unfold sample
  linear_combination u

#print axioms checked9
#print axioms split9

def packet10 : List (IP × IP) :=
    [(eraseC.result (listOf 1 10),[(0,1)]),
      (eraseC.result (listOf 0 3),[(0,1)]),
      (M10,[(68719476736,2),(4398046511104,-1)]),(X10,[(1073741824,-1)]),(B10,[(18014398509481984,-1)]),(D10,[(1152921504606846976,-1)])]

theorem checked10 : check packet10=true := by decide +kernel

theorem split10 {K : Type} [CommRing K] (w : Fin 11 → K) (hw : w 8=1) :
    fragment 1 1 w 1 10+fragment 1 1 w 0 3 =
      sample w M10*(w 7-2*w 6)+w 5*sample w X10+w 9*sample w B10+w 10*sample w D10 := by
  have u := check_sound (vec 1 1 w) packet10 checked10
  have ha := eraseC_valid w hw
  simp only [packet10,value,Fix.result_value ha,read_piece,read_unit,read_du,read_dx,read_ds,read_dr] at u
  unfold sample
  linear_combination u

#print axioms checked10
#print axioms split10
end
end MultiplicationBudget.BReflection.Balanced.Away
