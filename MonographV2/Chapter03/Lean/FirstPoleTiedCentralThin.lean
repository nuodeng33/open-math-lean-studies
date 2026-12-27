import FirstPoleTiedCentralApply
import FirstPoleTiedEmit
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch09

/-! Recover the nine original generators of bsdp in the archived coordinate order. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 85000000

open Sparse

open Ninth (chartVal)

def bsdpColumns : Fin 11 → Fin (6+2) := ![2,1,1,3,4,5,6,7,0,0,0]
def bsdpRaw (i : Fin 9) := unpackSPoly 63 (TransferCerts.sys011_reflection_balanced_complete_bsdp_orig.getD i.val 0)

theorem bsdpMatched (i : Fin 9) :
    Central.compareRows bsdpColumns (ready i) (bsdpRaw i)=true := by
  fin_cases i <;> decide +kernel

theorem exclude_bsdp {K : Type} [Field K] [CharP K 31] {z : State K}
    {β ℓ : K} (h : Limit z β ℓ) (d : z.w 2=1) (hr : z.H=1) (hs : z.S=0) : False := by
  let x : ℕ → K := fun i => if e : i < 6 then (![z.w 0,z.w 3,z.w 4,β,z.w 6,ℓ] : Fin 6 → K) ⟨i,e⟩ else 0
  have he : columns z β ℓ=chartVal x ∘ bsdpColumns := by
    funext i
    fin_cases i
    · rfl
    · exact hr
    · exact d
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hs
    · rfl
    · rfl
  have feed (i : Fin 9) : evalSPoly 6 x (bsdpRaw i)=0 := by
    have e := ready_zero h i
    rw [he] at e
    have t := bsdpMatched i
    rw [Central.compareRows,Bool.and_eq_true,decide_eq_true_eq] at t
    exact packed_archive_zero bsdpColumns (ready i) x (bsdpRaw i) t.1 t.2 e
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=63) TransferCerts.sys011_reflection_balanced_complete_bsdp_orig x _ TransferCerts.sys011_reflection_balanced_complete_bsdp_unit_ideal
  intro raw hr0
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr0
  have sz : TransferCerts.sys011_reflection_balanced_complete_bsdp_orig.length=9 := by decide +kernel
  rw [List.getElem_eq_getD 0]
  exact feed ⟨i,by omega⟩

#print axioms bsdpMatched
#print axioms exclude_bsdp
end
end MultiplicationBudget.BReflection.Balanced.Compensated
