import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import FirstPoleTiedExtra035

/-! The specialized rows in region n imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_nfb00 : Mode := ⟨true,false,false,false⟩
def slot_nfb00 : Fin 11 → Fin (8+2) := ![0,1,2,1,3,4,5,6,7,8,9]

theorem consume_nfb00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nfb00 j) (chartVal x ∘ slot_nfb00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=143) TransferExtra.sys035_reflection_balanced_complete_nfb00_orig x
  · intro raw hr
    simp only [TransferExtra.sys035_reflection_balanced_complete_nfb00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_nfb00 (face mode_nfb00 0) x (unpackSPoly 143 0x8000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_nfb00 (face mode_nfb00 1) x (unpackSPoly 143 0x10000100001e0000000400000001000000000200000c00000000010040050000000000008002)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_nfb00 (face mode_nfb00 2) x (unpackSPoly 143 0x200000100001e00000004000800010000000003000017000000000208000c0000000002004016000000000108400500000000010080020000000000088002000000000000c016000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_nfb00 (face mode_nfb00 3) x (unpackSPoly 143 0x10000100000500000004000000030000000002000002000000000108001600000000010040060000000000084002000000000000801c)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_nfb00 (face mode_nfb00 4) x (unpackSPoly 143 0x210000000000200000000200800140000000000088014000000000000c0030000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_nfb00 (face mode_nfb00 5) x (unpackSPoly 143 0x108000000002000010000000c004000010000000000a000000004000001e000000002000801d00000000000100170000000000004009)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_nfb00 (face mode_nfb00 6) x (unpackSPoly 143 0x2008000000002000200000000c004000200000000000a000020000000001c0000100000080014000000004008001e000000002008801d000000002000c00900000000200000130000000000090017000000000008401b000000000001401e0000000000008005)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_nfb00 (face mode_nfb00 7) x (unpackSPoly 143 0x210000000401b000200002000001d000200000000801d000010800000001b000010002008001d000010000008801d000010000000c001000010000000001e00000080000800140000000040000019000000002008401b000000002000801c000000000008c006000000000008000a000000000001000e0000000000004005)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_nfb00 (face mode_nfb00 8) x (unpackSPoly 143 0x20000000001e000010800000401b000010004000001c0000100020008019000010000001001e000010000000401e000000802000001d000000800000801d0000000040004019000000002000c012000000002000001e00000000000140140000000000008011)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_nfb00 (face mode_nfb00 9) x (unpackSPoly 143 0x2100000000009000200800000401b000200004000001c0002000020008019000200000001001e000200000000401e000020000008001e00002000000040060000100020000015000010000008401d000010000000801e000000802008001d000000800008801d000000800000c0090000008000000013000000006000001700000000400840190000000040008005000000002008c012000000002008000e0000000020010019000000002000401500000000000940140000000000088006000000000001800c000000000000c004000000000000001c)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_nfb00 (face mode_nfb00 10) x (unpackSPoly 143 0x210002000001b000210000000800600020080000000090002000020004019000200000000c00f0002000000000017000020000000001e00001080000800090000108000004014000010004000001600001000200840190000100020008009000010000008c00f000010000008000700001000000100030000008020000019000000800008401d0000008000008003000000004000400d0000000020088019000000002000c013000000002000001c0000000000090018000000000008401e00000000000140140000000000008018)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferExtra.sys035_reflection_balanced_complete_nfb00_unit_ideal

theorem reject_nfb00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c3 : y 3=1)
    (hz : ∀ j,evalTerms (face mode_nfb00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 8 then (![y 2,y 4,y 5,y 6,y 7,y 8,y 9,y 10] : Fin 8 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nfb00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_nfb00 x hz

#print axioms reject_nfb00

end
end MultiplicationBudget.BReflection.Balanced
