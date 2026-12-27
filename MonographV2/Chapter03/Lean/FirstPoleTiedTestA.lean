import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch04

/-! The t pivot with both leading directions selected, an unbounded octic displacement and integral final constant. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qtab10 : Mode := ⟨true,true,true,false⟩
def slot_qtab10 : Fin 11 → Fin (5+2) := ![1,1,0,2,3,0,1,1,4,5,6]

theorem consume_qtab10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtab10 j) (chartVal x ∘ slot_qtab10)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=10) TransferCerts.sys079_reflection_balanced_complete_qtab10_orig x
  · intro raw hr
    simp only [TransferCerts.sys079_reflection_balanced_complete_qtab10_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qtab10 (face mode_qtab10 0) x (unpackSPoly 10 0x8400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qtab10 (face mode_qtab10 1) x (unpackSPoly 10 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qtab10 (face mode_qtab10 2) x (unpackSPoly 10 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qtab10 (face mode_qtab10 3) x (unpackSPoly 10 0x800030000000000004003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qtab10 (face mode_qtab10 4) x (unpackSPoly 10 0x4200000020000000000084014)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qtab10 (face mode_qtab10 5) x (unpackSPoly 10 0x21000002000000000000401e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qtab10 (face mode_qtab10 6) x (unpackSPoly 10 0x401000002000000000008001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qtab10 (face mode_qtab10 7) x (unpackSPoly 10 0x40100001b000000040000401d000000002100001b000000002008001d000000000108401400000000000800190000000000004019)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qtab10 (face mode_qtab10 8) x (unpackSPoly 10 0x2000001c000000000100401d0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qtab10 (face mode_qtab10 9) x (unpackSPoly 10 0x40000001c000000000108001d0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qtab10 (face mode_qtab10 10) x (unpackSPoly 10 0x42000001b0000000401004009000000040000001600000000210800090000000020000016000000000108001900000000010040190000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys079_reflection_balanced_complete_qtab10_unit_ideal

theorem reject_qtab10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_qtab10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 4,y 8,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtab10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · rfl
    · exact c5
    · exact c6
    · exact c7
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qtab10 x hz

#print axioms reject_qtab10

end
end MultiplicationBudget.BReflection.Balanced
