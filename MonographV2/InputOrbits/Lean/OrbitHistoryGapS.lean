import OrbitHistoryCore

namespace MF25.FullOrbit.History.GapS
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option linter.style.longLine false

def source : Mat 6 6 := columns ⟨2,[
   2734,
   2746,
   2731,
   2794,
   3002,
   3754]⟩

private def moves : Fin 6 → Fin 6 := ![1, 2, 2, 3, 4, 5]
private def L : Packed := ⟨2,[
   2731,
   2733,
   2743,
   2794,
   2986,
   3754]⟩
private def U : Packed := ⟨2,[
   2747,
   2974,
   2746,
   2794,
   2986,
   3754]⟩

private theorem row0 : ∀ j : Fin 6, (lower (n:=6) L * tune moves source) 0 j = upper (n:=6) U 0 j := by decide +kernel
private theorem row1 : ∀ j : Fin 6, (lower (n:=6) L * tune moves source) 1 j = upper (n:=6) U 1 j := by decide +kernel
private theorem row2 : ∀ j : Fin 6, (lower (n:=6) L * tune moves source) 2 j = upper (n:=6) U 2 j := by decide +kernel
private theorem row3 : ∀ j : Fin 6, (lower (n:=6) L * tune moves source) 3 j = upper (n:=6) U 3 j := by decide +kernel
private theorem row4 : ∀ j : Fin 6, (lower (n:=6) L * tune moves source) 4 j = upper (n:=6) U 4 j := by decide +kernel
private theorem row5 : ∀ j : Fin 6, (lower (n:=6) L * tune moves source) 5 j = upper (n:=6) U 5 j := by decide +kernel

private theorem eliminate : lower L * tune moves source = upper U := by
  ext i j
  fin_cases i
  · exact row0 j
  · exact row1 j
  · exact row2 j
  · exact row3 j
  · exact row4 j
  · exact row5 j

theorem determinant : source.det = 1 :=
  determinant_of_rows source moves L U (1) eliminate (by decide +kernel) (by decide +kernel)

#print axioms determinant
end MF25.FullOrbit.History.GapS
