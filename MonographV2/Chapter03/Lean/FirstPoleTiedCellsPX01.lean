import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import FirstPoleTiedExtra053

/-! The specialized rows in region p imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_pxb00 : Mode := ⟨false,true,false,false⟩
def slot_pxb00 : Fin 11 → Fin (8+2) := ![2,1,0,3,4,1,5,6,7,8,9]

theorem consume_pxb00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pxb00 j) (chartVal x ∘ slot_pxb00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=2222) TransferExtra.sys053_reflection_balanced_complete_pxb00_orig x
  · intro raw hr
    simp only [TransferExtra.sys053_reflection_balanced_complete_pxb00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_pxb00 (face mode_pxb00 0) x (unpackSPoly 2222 0x108000b000000000000400b000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_pxb00 (face mode_pxb00 1) x (unpackSPoly 2222 0x10000000001e00000004000800010000000002000015000000000008000c0000000000004017000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_pxb00 (face mode_pxb00 2) x (unpackSPoly 2222 0x200000000001e0000000401000001000000000100000c0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_pxb00 (face mode_pxb00 3) x (unpackSPoly 2222 0x20000000040050000100000000005000000040100400300000004000800030000000400004002000000040000000b000000000200000100000000010800160000000001004002000000000100000b000000000008000200000000000040090000000000000007)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_pxb00 (face mode_pxb00 4) x (unpackSPoly 2222 0x2100000000002000000800000401600000000210800140000000003000008)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_pxb00 (face mode_pxb00 5) x (unpackSPoly 2222 0x40000000000010000108000000002000000004008001e000000002200000a)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_pxb00 (face mode_pxb00 6) x (unpackSPoly 2222 0x2008000000002000000004100001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_pxb00 (face mode_pxb00 7) x (unpackSPoly 2222 0x400000000001d000200800000401b000200002008001d000200000200000a000010800000001b000010002100001d000000800108001400000000410040190000000040080019000000004000401d0000000040000014000000002200001d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_pxb00 (face mode_pxb00 8) x (unpackSPoly 2222 0x200800000001b000200002100001d000010004000001c000000802008001d000000800200000a00000000600040170000000041000019)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_pxb00 (face mode_pxb00 9) x (unpackSPoly 2222 0x200004000001c000000802100001d0000000060000017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_pxb00 (face mode_pxb00 10) x (unpackSPoly 2222 0x4000001000014000210002000001b0002008000080009000200800000000a00020000400040160002000021000019000010800100000900001000400000160000008021004019000000802008001900000080200040120000008020000009000000800200001e00000000600040170000000041000016)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferExtra.sys053_reflection_balanced_complete_pxb00_unit_ideal

theorem reject_pxb00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=1)
    (hz : ∀ j,evalTerms (face mode_pxb00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 8 then (![y 0,y 3,y 4,y 6,y 7,y 8,y 9,y 10] : Fin 8 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pxb00 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · rfl
    · exact c5
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_pxb00 x hz

#print axioms reject_pxb00

end
end MultiplicationBudget.BReflection.Balanced
