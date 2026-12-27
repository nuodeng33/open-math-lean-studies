import FirstPoleTiedCentralApply
import FirstPoleTiedEmit
import BReflection.TransferResidueConsumer
import CF010.Final

/-! Recover the nine original generators of bsc in the archived coordinate order. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 85000000

open Sparse

open Ninth (chartVal)

def bscColumns : Fin 11 → Fin (7+2) := ![1,2,3,4,5,6,7,8,1,0,0]
def bscRaw (i : Fin 9) := unpackSPoly 2502 (System010.orig.getD i.val 0)

theorem bscMatched (i : Fin 9) :
    Central.compareRows bscColumns (ready i) (bscRaw i)=true := by
  fin_cases i <;> decide +kernel

theorem exclude_bsc {K : Type} [Field K] [CharP K 31] {z : State K}
    {β ℓ : K} (h : Limit z β ℓ) (a : z.w 0=1) (hs : z.S=1) : False := by
  let x : ℕ → K := fun i => if e : i < 7 then (![z.H,z.w 2,z.w 3,z.w 4,β,z.w 6,ℓ] : Fin 7 → K) ⟨i,e⟩ else 0
  have he : columns z β ℓ=chartVal x ∘ bscColumns := by
    funext i
    fin_cases i
    · exact a
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hs
    · rfl
    · rfl
  have feed (i : Fin 9) : evalSPoly 7 x (bscRaw i)=0 := by
    have e := ready_zero h i
    rw [he] at e
    have t := bscMatched i
    rw [Central.compareRows,Bool.and_eq_true,decide_eq_true_eq] at t
    exact packed_archive_zero bscColumns (ready i) x (bscRaw i) t.1 t.2 e
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=2502) System010.orig x _ System010.sys010_reflection_balanced_complete_bsc_unit_ideal
  intro raw hr0
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr0
  have sz : System010.orig.length=9 := by decide +kernel
  rw [List.getElem_eq_getD 0]
  exact feed ⟨i,by omega⟩

#print axioms bscMatched
#print axioms exclude_bsc
end
end MultiplicationBudget.BReflection.Balanced.Compensated
