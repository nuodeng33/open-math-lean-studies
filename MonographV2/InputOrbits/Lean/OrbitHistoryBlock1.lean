import OrbitHistoryCore

namespace MF25.FullOrbit.History.Block1
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.style.longLine false

def source : Mat 8 8 := columns ⟨2,[
   43691,
   43706,
   43754,
   44010,
   48810,
   64170,
   43895,
   46970]⟩

private def moves : Fin 8 → Fin 8 := ![0, 2, 3, 4, 5, 6, 6, 7]
private def L : Packed := ⟨3,[
   9586981,
   9586988,
   9587036,
   9587436,
   9590620,
   9612468,
   9819996,
   11192612]⟩
private def U : Packed := ⟨3,[
   9849125,
   11684140,
   7490404,
   11684644,
   7756068,
   13289764,
   9849124,
   5392676]⟩

private theorem row0 : ∀ j : Fin 8, (lower (n:=8) L * tune moves source) 0 j = upper (n:=8) U 0 j := by decide +kernel
private theorem row1 : ∀ j : Fin 8, (lower (n:=8) L * tune moves source) 1 j = upper (n:=8) U 1 j := by decide +kernel
private theorem row2 : ∀ j : Fin 8, (lower (n:=8) L * tune moves source) 2 j = upper (n:=8) U 2 j := by decide +kernel
private theorem row3 : ∀ j : Fin 8, (lower (n:=8) L * tune moves source) 3 j = upper (n:=8) U 3 j := by decide +kernel
private theorem row4 : ∀ j : Fin 8, (lower (n:=8) L * tune moves source) 4 j = upper (n:=8) U 4 j := by decide +kernel
private theorem row5 : ∀ j : Fin 8, (lower (n:=8) L * tune moves source) 5 j = upper (n:=8) U 5 j := by decide +kernel
private theorem row6 : ∀ j : Fin 8, (lower (n:=8) L * tune moves source) 6 j = upper (n:=8) U 6 j := by decide +kernel
private theorem row7 : ∀ j : Fin 8, (lower (n:=8) L * tune moves source) 7 j = upper (n:=8) U 7 j := by decide +kernel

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

theorem determinant : source.det = -2 :=
  determinant_of_rows source moves L U (-2) eliminate (by decide +kernel) (by decide +kernel)

#print axioms determinant
end MF25.FullOrbit.History.Block1
