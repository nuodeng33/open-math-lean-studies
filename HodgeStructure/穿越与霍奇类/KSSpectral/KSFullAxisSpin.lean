import KSFullRational

namespace KSFull
open NineTable

theorem eLink (i : V) : E i.succ = signedMat (gamma i) * E 0 := by
  simp only [E,P,pcol,Fin.cons_zero,Fin.cons_succ,← signedComp,Matrix.mul_assoc]

theorem generator (i : V) : E i.succ * E 0 = signedMat (gamma i) := by
  rw [eLink,Matrix.mul_assoc,eSquare, show eps 0 = 1 by decide,one_smul,mul_one]

theorem generatorProduct (i j : V) :
    E i.succ * E j.succ = -(signedMat (gamma i) * signedMat (gamma j)) := by
  rw [←generator i,←generator j,Matrix.mul_assoc,← Matrix.mul_assoc (E 0),eAnti 0 j.succ (Ne.symm (Fin.succ_ne_zero _))]
  rw [neg_mul,mul_neg,Matrix.mul_assoc (E j.succ),eSquare,
      show eps 0 = 1 by decide,one_smul,mul_one,neg_neg]

theorem centerE : E 1 * E 2 = signedMat complexUnit := by
  change E (0:V).succ * E (1:V).succ = _
  rw [generatorProduct,signedComp,funext unitCheck,←signedComp,signedDiag,neg_smul,
    one_smul,neg_mul,one_mul,neg_neg]

theorem qCenter : eqAxis 1 * eqAxis 2 = rational (signedMat complexUnit) := by
  rw [eqAxis,eqAxis,←map_mul,centerE]

end KSFull
