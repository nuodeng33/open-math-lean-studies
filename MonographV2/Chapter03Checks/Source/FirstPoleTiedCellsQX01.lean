import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import FirstPoleTiedExtra085

/-! The specialized rows in region q imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qtfb00 : Mode := ⟨true,true,false,false⟩
def slot_qtfb00 : Fin 11 → Fin (5+2) := ![0,1,0,1,2,0,1,3,4,5,6]

theorem consume_qtfb00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtfb00 j) (chartVal x ∘ slot_qtfb00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=7) TransferExtra.sys085_reflection_balanced_complete_qtfb00_orig x
  · intro raw hr
    simp only [TransferExtra.sys085_reflection_balanced_complete_qtfb00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qtfb00 (face mode_qtfb00 0) x (unpackSPoly 7 0x400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qtfb00 (face mode_qtfb00 1) x (unpackSPoly 7 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qtfb00 (face mode_qtfb00 2) x (unpackSPoly 7 0x84001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qtfb00 (face mode_qtfb00 3) x (unpackSPoly 7 0x80003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qtfb00 (face mode_qtfb00 4) x (unpackSPoly 7 0x4200000020000000000004014)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qtfb00 (face mode_qtfb00 5) x (unpackSPoly 7 0x21000002000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qtfb00 (face mode_qtfb00 6) x (unpackSPoly 7 0x401000002000000000000401e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qtfb00 (face mode_qtfb00 7) x (unpackSPoly 7 0x40000001d000000002100001b000000002000401d00000000010040140000000000000019)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qtfb00 (face mode_qtfb00 8) x (unpackSPoly 7 0x2000001c000000000100001d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qtfb00 (face mode_qtfb00 9) x (unpackSPoly 7 0x40000001c000000000100401d0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qtfb00 (face mode_qtfb00 10) x (unpackSPoly 7 0x42000001b0000000401000009000000002100400900000000200000160000000001000019)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferExtra.sys085_reflection_balanced_complete_qtfb00_unit_ideal

theorem reject_qtfb00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=1) (c5 : y 5=0) (c6 : y 6=1)
    (hz : ∀ j,evalTerms (face mode_qtfb00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 4,y 7,y 8,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtfb00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · exact c5
    · exact c6
    · rfl
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qtfb00 x hz

#print axioms reject_qtfb00

end
end MultiplicationBudget.BReflection.Balanced
