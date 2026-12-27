import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import FirstPoleTiedExtra057

/-! The specialized rows in region p imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_pxg00 : Mode := ⟨false,true,false,false⟩
def slot_pxg00 : Fin 11 → Fin (7+2) := ![2,0,0,3,1,1,4,5,6,7,8]

theorem consume_pxg00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pxg00 j) (chartVal x ∘ slot_pxg00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=12) TransferExtra.sys057_reflection_balanced_complete_pxg00_orig x
  · intro raw hr
    simp only [TransferExtra.sys057_reflection_balanced_complete_pxg00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_pxg00 (face mode_pxg00 0) x (unpackSPoly 12 0x8000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_pxg00 (face mode_pxg00 1) x (unpackSPoly 12 0x800000001e0000000020080001000000000008000c00000000000040170000000000000015)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_pxg00 (face mode_pxg00 2) x (unpackSPoly 12 0x10000000001e0000000020000001000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_pxg00 (face mode_pxg00 3) x (unpackSPoly 12 0x100000004005000000002000400300000000000800160000000000004002)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_pxg00 (face mode_pxg00 4) x (unpackSPoly 12 0x10800000000200000000010800140000000000000008)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_pxg00 (face mode_pxg00 5) x (unpackSPoly 12 0x2000000000010000008400000002000000000208001e000000000100000a)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_pxg00 (face mode_pxg00 6) x (unpackSPoly 12 0x100400000002000000000200001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_pxg00 (face mode_pxg00 7) x (unpackSPoly 12 0x10040000401b000010000108001d000010000000000a000000800100001d00000004000800140000000002004019)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_pxg00 (face mode_pxg00 8) x (unpackSPoly 12 0x10000100001d000000800200001c000000040108001d000000040000000a0000000003004017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_pxg00 (face mode_pxg00 9) x (unpackSPoly 12 0x10000200001c000000040100001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_pxg00 (face mode_pxg00 10) x (unpackSPoly 12 0x200000000014000010800100001b0000100400080009000010000200401600000084000000090000000401004019)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferExtra.sys057_reflection_balanced_complete_pxg00_unit_ideal

theorem reject_pxg00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=1)
    (hz : ∀ j,evalTerms (face mode_pxg00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 0,y 3,y 6,y 7,y 8,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pxg00 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_pxg00 x hz

#print axioms reject_pxg00

end
end MultiplicationBudget.BReflection.Balanced
