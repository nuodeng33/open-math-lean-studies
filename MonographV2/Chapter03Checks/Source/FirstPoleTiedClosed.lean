import FirstPoleTiedCloseM
import FirstPoleTiedCloseNA
import FirstPoleTiedCloseNF
import FirstPoleTiedCloseNS
import FirstPoleTiedClosePD
import FirstPoleTiedClosePX
import FirstPoleTiedClosePT
import FirstPoleTiedCloseQDA
import FirstPoleTiedCloseQDF
import FirstPoleTiedCloseQDS
import FirstPoleTiedCloseQXA
import FirstPoleTiedCloseQXF
import FirstPoleTiedCloseQXS
import FirstPoleTiedCloseQTA
import FirstPoleTiedCloseQTF
import FirstPoleTiedCloseQTS

/-! Choose one of eight residual cases from the forty-nine normalized directions. The axis priority fixes every earlier vanishing condition. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 9600000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem Direction.reduce {h s : Bool} (d : Direction V z h s) (p : Chart V h s R S z) :
    Corner V z h s := by
  cases d with
  | ma a o => exact .main a o
  | m i a o =>
    fin_cases i
    · exact reduce_mb p a o
    · exact reduce_mg p a o
    · exact reduce_mr p a o
  | n i j d o =>
    fin_cases i <;> fin_cases j
    · exact reduce_nab p d o
    · exact reduce_nag p d o
    · exact reduce_nar p d o
    · exact reduce_nfb p d o
    · exact reduce_nfg p d o
    · exact reduce_nfr p d o
    · exact reduce_nsb p d o
    · exact reduce_nsg p d o
    · exact reduce_nsr p d o
  | p i j x o =>
    fin_cases i <;> fin_cases j
    · exact reduce_pdb p x o
    · exact reduce_pdg p x o
    · exact reduce_pdr p x o
    · exact reduce_pxb p x o
    · exact reduce_pxg p x o
    · exact reduce_pxr p x o
    · exact reduce_ptb p x o
    · exact reduce_ptg p x o
    · exact reduce_ptr p x o
  | q i j k x d o =>
    fin_cases i <;> fin_cases j <;> fin_cases k
    · exact reduce_qdab p x d o
    · exact reduce_qdag p x d o
    · exact reduce_qdar p x d o
    · exact reduce_qdfb p x d o
    · exact reduce_qdfg p x d o
    · exact reduce_qdfr p x d o
    · exact reduce_qdsb p x d o
    · exact reduce_qdsg p x d o
    · exact reduce_qdsr p x d o
    · exact reduce_qxab p x d o
    · exact reduce_qxag p x d o
    · exact reduce_qxar p x d o
    · exact reduce_qxfb p x d o
    · exact reduce_qxfg p x d o
    · exact reduce_qxfr p x d o
    · exact reduce_qxsb p x d o
    · exact reduce_qxsg p x d o
    · exact reduce_qxsr p x d o
    · exact reduce_qtab p x d o
    · exact reduce_qtag p x d o
    · exact reduce_qtar p x d o
    · exact reduce_qtfb p x d o
    · exact reduce_qtfg p x d o
    · exact reduce_qtfr p x d o
    · exact reduce_qtsb p x d o
    · exact reduce_qtsg p x d o
    · exact reduce_qtsr p x d o

#print axioms Direction.reduce
end
end MultiplicationBudget.BReflection.Balanced
