import OrbitHistoryCore

namespace MF25.FullOrbit.History.RemainderS
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.style.longLine false

def source : Mat 14 14 := columns ⟨7,[
   159704012627178507275177304129,
   159704012627178507275443642432,
   159704012627178507309534945344,
   159704012627178511673221718208,
   159704012627179070225128628288,
   159704012636401879312029982784,
   159704013807770127992586510400,
   159723355440292341341970505792,
   157228132548607183775425634368,
   162179892705677773181157384256,
   157228132539455869366964330560,
   162179891534309528898112593984,
   157227982604320601137231175744,
   80475887598985771360713907008]⟩

private def moves : Fin 14 → Fin 14 := ![0, 4, 5, 4, 7, 9, 10, 12, 10, 10, 13, 12, 12, 13]
private def L : Packed := ⟨3,[
   2513169434917,
   2513169434924,
   2513169434980,
   2513169435419,
   2513169438501,
   2513169467620,
   2513169697563,
   2513171528483,
   2513185949485,
   2513286842724,
   2513857661531,
   2521623353564,
   2573298977060,
   3061985692004]⟩
private def U : Packed := ⟨8,[
   2606329403499835044909425608392833,
   3052621333462398603711659617845632,
   2849639091790066645273828254646400,
   2160037472333086479719505778999424,
   2606408631667034782241745673420928,
   1713824461052731283649692069560448,
   1957292604459084040099101803577472,
   1957213376296569847537627320844416,
   4553598255733505296250657640054912,
   2200602291545093740306196234010752,
   578009832733247561252615210696832,
   1713824462261657103263221732638848,
   2606408631662349309247019152343168,
   2849718318743655089996792623825024]⟩

private theorem row0 : ∀ j : Fin 14, (lower (n:=14) L * tune moves source) 0 j = upper (n:=14) U 0 j := by decide +kernel
private theorem row1 : ∀ j : Fin 14, (lower (n:=14) L * tune moves source) 1 j = upper (n:=14) U 1 j := by decide +kernel
private theorem row2 : ∀ j : Fin 14, (lower (n:=14) L * tune moves source) 2 j = upper (n:=14) U 2 j := by decide +kernel
private theorem row3 : ∀ j : Fin 14, (lower (n:=14) L * tune moves source) 3 j = upper (n:=14) U 3 j := by decide +kernel
private theorem row4 : ∀ j : Fin 14, (lower (n:=14) L * tune moves source) 4 j = upper (n:=14) U 4 j := by decide +kernel
private theorem row5 : ∀ j : Fin 14, (lower (n:=14) L * tune moves source) 5 j = upper (n:=14) U 5 j := by decide +kernel
private theorem row6 : ∀ j : Fin 14, (lower (n:=14) L * tune moves source) 6 j = upper (n:=14) U 6 j := by decide +kernel
private theorem row7 : ∀ j : Fin 14, (lower (n:=14) L * tune moves source) 7 j = upper (n:=14) U 7 j := by decide +kernel
private theorem row8 : ∀ j : Fin 14, (lower (n:=14) L * tune moves source) 8 j = upper (n:=14) U 8 j := by decide +kernel
private theorem row9 : ∀ j : Fin 14, (lower (n:=14) L * tune moves source) 9 j = upper (n:=14) U 9 j := by decide +kernel
private theorem row10 : ∀ j : Fin 14, (lower (n:=14) L * tune moves source) 10 j = upper (n:=14) U 10 j := by decide +kernel
private theorem row11 : ∀ j : Fin 14, (lower (n:=14) L * tune moves source) 11 j = upper (n:=14) U 11 j := by decide +kernel
private theorem row12 : ∀ j : Fin 14, (lower (n:=14) L * tune moves source) 12 j = upper (n:=14) U 12 j := by decide +kernel
private theorem row13 : ∀ j : Fin 14, (lower (n:=14) L * tune moves source) 13 j = upper (n:=14) U 13 j := by decide +kernel

private theorem eliminate : lower L * tune moves source = upper U := by
  ext i j
  fin_cases i
  · exact row0 j
  · exact row1 j
  · exact row2 j
  · exact row3 j
  · exact row4 j
  · exact row5 j
  · exact row6 j
  · exact row7 j
  · exact row8 j
  · exact row9 j
  · exact row10 j
  · exact row11 j
  · exact row12 j
  · exact row13 j

theorem determinant : source.det = -12 :=
  determinant_of_rows source moves L U (-12) eliminate (by decide +kernel) (by decide +kernel)

#print axioms determinant
end MF25.FullOrbit.History.RemainderS
