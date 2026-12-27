import QuadraticQuotient
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots.TwoRoot
open Topology Filter
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
def denForm : E := (.add (.add (.add (.mul (.mul (.lit (2763673)) E.y) E.v) (.mul (.lit (491896022)) (.mul E.v E.v))) (.mul (.lit (-1)) (.mul (.lit (425396426)) E.v))) (.mul (.lit (-1)) (.lit (136949198))))
def offForm : E := (.add (.add (.add (.add (.mul (.lit (2763673)) (.mul E.y E.y)) (.mul (.mul (.lit (491896022)) E.y) E.v)) (.mul (.lit (-1)) (.mul (.lit (466196548)) E.y))) (.mul (.lit (730216683)) E.v)) (.mul (.lit (-1)) (.lit (670336542))))
def wholeForm : E := (.mul (.add (.lit (1)) (.mul (.lit (-1)) (.mul (.mul (.lit (4)) E.v) (.add (.lit (-1)) (.mul (.lit (-1)) E.y))))) (.mul denForm denForm))
def numForm (α l e:ℝ) : E :=
 let h : E := (.lit (-1 / 3))
 let j : E := (.lit (-671 / 516))
 let m : E := (.lit (-783751277 / 183184128))
 let x : E := (.add (.lit (-1)) (.mul (.lit (-1)) E.y))
 let D : E := (.add (.lit (1)) (.mul (.lit (-1)) (.mul (.mul (.lit (4)) E.v) x)))
 let B : E := (.add E.y E.v)
 let d : E := denForm
 let o : E := offForm
 let jn : E := (.mul (.add (.mul (.add (.lit (1)) (.mul (.mul (.lit (4)) x) E.y)) d) (.mul o D)) (.lit (1/(2))))
 let kn : E := (.mul (.add (.add (.mul (.add (.add (.mul (.lit (2)) E.y) (.mul (.mul (.lit (4)) x) (.mul E.y E.y))) E.v) (.mul d d)) (.mul (.mul (.mul (.mul (.lit (2)) o) E.y) D) d)) (.mul (.lit (-1)) (.mul (.mul E.v (.mul o o)) D))) (.lit (1/(4))))
 let pn : E := (.add (.mul (.add (.lit (1)) (.mul (.lit (-1)) (.mul (.lit (2)) E.v))) d) (.mul (.lit (-1)) jn))
 let c0 : E := (.add (.add (.add (.add (.lit (155 / 258)) (.mul E.v (.lit (252 / 258)))) (.mul (.lit (-1)) (.mul h B))) (.mul (.lit (-1)) j)) (.mul (.lit (-1)) (.mul (.lit (2)) x)))
 let c1n : E := (.add (.add (.mul (.add (.add (.lit (-889 / 258)) (.mul E.v (.lit (2731 / 516)))) (.mul (.lit (-1)) (.mul j B))) d) (.mul (.lit (-1)) jn)) (.mul (.lit (-1)) (.mul h pn)))
 let d0 : E := (.add (.add (.add (.lit (814281965 / 91592064)) (.mul E.v (.lit ((762497903 - 814281965) / 91592064)))) (.mul (.lit (-1)) m)) (.mul (.lit (-1)) (.mul h (.add (.mul (.mul (.lit (2)) j) E.v) (.lit (1))))))
 let d1 : E := (.add (.add (.add (.add (.add (.add (.lit (-2195570761 / 91592064)) (.mul E.v (.lit (51748235 / 20353792 + 2195570761 / 91592064)))) (.mul (.lit (-1)) (.mul B m))) (.mul (.lit (-1)) (.mul h c0))) (.mul (.lit (-1)) (.mul E.v (.mul j j)))) (.mul (.lit (-1)) j)) (.mul (.lit (-1)) x))
 (.add (.add (.mul D (.add (.mul (.mul pn (.lit (e))) d) (.mul (.lit (-1)) (.mul kn (.lit (1 + 7 * l / 3)))))) (.mul (.lit (α)) (.add (.mul (.add (.mul c0 d1) (.mul (.lit (-1)) (.mul (.mul (.mul (.lit (2)) x) c0) d0))) (.mul d d)) (.mul (.mul (.add d0 (.mul (.lit (-1)) (.mul (.mul (.lit (2)) E.v) d1))) c1n) d)))) (.mul (.lit (l)) (.add (.add (.mul (.mul (.mul (.lit (2)) c0) c1n) d) (.mul (.lit (-1)) (.mul (.mul (.mul (.lit (2)) x) (.mul c0 c0)) (.mul d d)))) (.mul (.lit (-1)) (.mul (.mul (.lit (2)) E.v) (.mul c1n c1n))))))
theorem evalWhole (v y:ℝ) : wholeForm.val v y=upperWhole v y := by
 unfold wholeForm upperWhole denForm upperDen;dsimp [E.val];ring
theorem evalNumerator (α l e v y:ℝ) : (numForm α l e).val v y=upperNumerator α l e v y := by
 unfold numForm upperNumerator denForm offForm upperDen upperOff
 dsimp only [E.val]
 ring
theorem whole0 (y:ℝ) : wholeForm.val 0 y≠0 := by rw [evalWhole];norm_num [upperWhole,upperDen]
#print axioms evalNumerator
end
end StructureCompetition.Physical45.CompensationRoots.TwoRoot
