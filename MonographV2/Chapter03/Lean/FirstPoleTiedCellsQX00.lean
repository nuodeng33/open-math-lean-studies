import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import FirstPoleTiedExtra060

/-! The specialized rows in region q imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qdab00 : Mode := ⟨true,true,false,false⟩
def slot_qdab00 : Fin 11 → Fin (8+2) := ![1,1,1,2,3,4,5,6,7,8,9]

theorem consume_qdab00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdab00 j) (chartVal x ∘ slot_qdab00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=915) TransferExtra.sys060_reflection_balanced_complete_qdab00_orig x
  · intro raw hr
    simp only [TransferExtra.sys060_reflection_balanced_complete_qdab00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qdab00 (face mode_qdab00 0) x (unpackSPoly 915 0x200000b0000000001000004000000000008400b0000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qdab00 (face mode_qdab00 1) x (unpackSPoly 915 0x10000100001e00000004000040010000000003000017000000000200400c00000000020000160000000001004005000000000100000200000000000040020000000000000016)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qdab00 (face mode_qdab00 2) x (unpackSPoly 915 0x200000100001e00000004000800010000000003000017000000000208000c00000000020000160000000001080005000000000100000200000000000800020000000000000016)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qdab00 (face mode_qdab00 3) x (unpackSPoly 915 0x200000100000500001000010000050000000401000002000000040008000300000004000040030000000400000004000000000300000900000000020800020000000002004002000000000200000e000000000108401600000000010800060000000001004006000000000100000f0000000000084002000000000008001c000000000000401c000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qdab00 (face mode_qdab00 4) x (unpackSPoly 915 0x210000000000200000080010000160000000020084014000000002000001b000000000100000d0000000000084014000000000008000300000000000040030000000000000008)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qdab00 (face mode_qdab00 5) x (unpackSPoly 915 0x1080000000020000100000000004000000004000401e000000002000401d00000000200000090000000000004017000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qdab00 (face mode_qdab00 6) x (unpackSPoly 915 0x20080000000020002000000000004000000004008001e000000002008001d00000000200000090000000000080017000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qdab00 (face mode_qdab00 7) x (unpackSPoly 915 0x210000000001b000200800000001b000200002000401d000200000000401d0002000000000001000010800000001b000010002008001d000010000008001d000010000000000100000080010000120000008000084014000000800000001b000000004100001d00000000400800190000000040004019000000004000001b000000002100001b000000002008401b000000002008001c000000002000401c00000000010000140000000000084006000000000008000e000000000000400e0000000000000001)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qdab00 (face mode_qdab00 8) x (unpackSPoly 915 0x10800000001b000010004000001c0000100020000019000010000000001e000000802000401d000000800000401d0000008000000009000000006000001700000000400040190000000040000005000000002000401200000000200000190000000000004014000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qdab00 (face mode_qdab00 9) x (unpackSPoly 915 0x200800000001b000200004000001c0002000020000019000200000000001e000000802008001d000000800008001d0000008000000009000000006000001700000000400800190000000040000005000000002008001200000000200000190000000000080014000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qdab00 (face mode_qdab00 10) x (unpackSPoly 915 0x210002000001b000210000000000600020080000040090002008000000014000200004000001600020000200040190002000020000009000200000000400f000200000000000300001080000800090000108000000014000010004000001600001000200800190000100020000009000010000008000f000010000000000300000080210000120000008020080019000000802000401900000080200000170000008001000004000000800008401d00000080000800030000008000004003000000800000001400000000600000170000000041000019000000004008000d000000004000400d000000004000000e000000002100001e000000002008401900000000200800130000000020004013000000000100000b0000000000084018000000000008001400000000000040140000000000000010)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferExtra.sys060_reflection_balanced_complete_qdab00_unit_ideal

theorem reject_qdab00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=1)
    (hz : ∀ j,evalTerms (face mode_qdab00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 8 then (![y 3,y 4,y 5,y 6,y 7,y 8,y 9,y 10] : Fin 8 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdab00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qdab00 x hz

#print axioms reject_qdab00

end
end MultiplicationBudget.BReflection.Balanced
