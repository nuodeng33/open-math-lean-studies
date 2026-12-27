import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch06
import BReflection.TransferCerts.Batch05
import BReflection.TransferCerts.Batch13

/-! The specialized rows in region n imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_nab11 : Mode := ⟨true,false,true,true⟩
def slot_nab11 : Fin 11 → Fin (7+2) := ![1,1,2,3,4,5,6,1,1,7,8]

theorem consume_nab11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nab11 j) (chartVal x ∘ slot_nab11)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=29) TransferCerts.sys030_reflection_balanced_complete_nab11_orig x
  · intro raw hr
    simp only [TransferCerts.sys030_reflection_balanced_complete_nab11_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_nab11 (face mode_nab11 0) x (unpackSPoly 29 0x4000000b00000000200040040000000020000007000000000108000b0000000000008004000000000000400e000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_nab11 (face mode_nab11 1) x (unpackSPoly 29 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_nab11 (face mode_nab11 2) x (unpackSPoly 29 0x1000001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_nab11 (face mode_nab11 3) x (unpackSPoly 29 0x200000020000000001000003000000000008000300000000000040040000000000000007)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_nab11 (face mode_nab11 4) x (unpackSPoly 29 0x20000016)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_nab11 (face mode_nab11 5) x (unpackSPoly 29 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_nab11 (face mode_nab11 6) x (unpackSPoly 29 0x1000000000020000000020000012)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_nab11 (face mode_nab11 7) x (unpackSPoly 29 0x10000000001b000000800000001b000000002000401200000000200000040000000001080014000000000000801b00000000000040110000000000000013)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_nab11 (face mode_nab11 8) x (unpackSPoly 29 0x800000401b000000800000001d000000040008001d0000000000100015000000000008801d00000000000840060000000000080016000000000000c009000000000000801800000000000040130000000000000018)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_nab11 (face mode_nab11 9) x (unpackSPoly 29 0x10000000401b0000100000000006000000800000000c000000040100001d00000000200800060000000020004003000000002000001e000000000100801d00000000010040060000000001000016000000000010001300000000000840120000000000080010000000000000c009000000000000801a000000000000401b000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_nab11 (face mode_nab11 10) x (unpackSPoly 29 0x1000000800090000100000004014000010000000000e00000080010000090000008000004014000000800000000b00000004200000120000000401000019000000040008001900000004000040170000000400000011000000002008000d0000000020008004000000002000401e0000000020000004000000000108401d000000000108000400000000010080030000000001004003000000000010001e0000000000088003000000000008401e000000000008000e000000000000c014000000000000801c00000000000040150000000000000007)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys030_reflection_balanced_complete_nab11_unit_ideal

theorem reject_nab11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_nab11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 2,y 3,y 4,y 5,y 6,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nab11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c7
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_nab11 x hz

#print axioms reject_nab11

def mode_nag01 : Mode := ⟨true,false,false,true⟩
def slot_nag01 : Fin 11 → Fin (7+2) := ![1,0,2,3,1,4,5,6,1,7,8]

theorem consume_nag01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nag01 j) (chartVal x ∘ slot_nag01)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=21) TransferCerts.sys032_reflection_balanced_complete_nag01_orig x
  · intro raw hr
    simp only [TransferCerts.sys032_reflection_balanced_complete_nag01_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_nag01 (face mode_nag01 0) x (unpackSPoly 21 0x8000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_nag01 (face mode_nag01 1) x (unpackSPoly 21 0x800100001e00000004000800010000000003000017000000000208000c0000000002004016000000000200001700000000010840050000000001080010000000000100800200000000010040070000000001000006000000000010000a000000000008800200000000000840190000000000080009000000000000c0160000000000008007000000000000400c0000000000000007)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_nag01 (face mode_nag01 2) x (unpackSPoly 21 0x10000100001e0000000400000001000000000200000c00000000010040050000000001000010000000000000800200000000000040190000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_nag01 (face mode_nag01 3) x (unpackSPoly 21 0x100001000005000000040000000300000000020000020000000001080016000000000100400600000000010000090000000000084002000000000008001b000000000000801c000000000000401c)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_nag01 (face mode_nag01 5) x (unpackSPoly 21 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_nag01 (face mode_nag01 6) x (unpackSPoly 21 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_nag01 (face mode_nag01 7) x (unpackSPoly 21 0x10000000001b0000000000080014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_nag01 (face mode_nag01 8) x (unpackSPoly 21 0x800000401b000000800000001d000000002008001d0000000000100015000000000008801d00000000000840060000000000080016000000000000c009000000000000801800000000000040130000000000000018)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_nag01 (face mode_nag01 9) x (unpackSPoly 21 0x10000000401b0000100000000006000000002000001d000000000000801d00000000000040060000000000000016)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_nag01 (face mode_nag01 10) x (unpackSPoly 21 0x1000000800090000100000004014000010000000000e00000080000000090000000020000019000000000008401d000000000008000400000000000080030000000000004003)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys032_reflection_balanced_complete_nag01_unit_ideal

theorem reject_nag01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c4 : y 4=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_nag01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 2,y 3,y 5,y 6,y 7,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nag01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · rfl
    · exact c4
    · rfl
    · rfl
    · rfl
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_nag01 x hz

#print axioms reject_nag01

def mode_nar10 : Mode := ⟨true,false,true,false⟩
def slot_nar10 : Fin 11 → Fin (6+2) := ![1,0,2,3,0,4,5,1,6,7,1]

theorem consume_nar10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nar10 j) (chartVal x ∘ slot_nar10)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=70) TransferCerts.sys034_reflection_balanced_complete_nar10_orig x
  · intro raw hr
    simp only [TransferCerts.sys034_reflection_balanced_complete_nar10_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_nar10 (face mode_nar10 1) x (unpackSPoly 70 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_nar10 (face mode_nar10 4) x (unpackSPoly 70 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_nar10 (face mode_nar10 5) x (unpackSPoly 70 0x1000000001c0000008400000002000000800010000a00000080000840060000008000080006000000800000c004000000800000800d0000008000004019000000800000001a000000004008001e0000000020100015000000002008801d00000000200840060000000020080016000000002000c0090000000020008018000000002000401300000000200000180000000000184009000000000018001d0000000000108007000000000010400c00000000001000060000000000090017000000000008c01e0000000000088019000000000008400a0000000000080014000000000001401e0000000000010003000000000000c0150000000000008018000000000000401d)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_nar10 (face mode_nar10 6) x (unpackSPoly 70 0x800000001b0000000400000002000000000010000a00000000000840060000000000080006000000000000c004000000000000800d0000000000004019000000000000001a)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_nar10 (face mode_nar10 7) x (unpackSPoly 70 0x800000401b0000008000000006000000040000001b000000002008001d0000000000100001000000000008801d0000000000084019000000000008000a000000000000c001000000000000801d0000000000000003)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_nar10 (face mode_nar10 8) x (unpackSPoly 70 0x1000008001e00000100000040060000010000000003000000840000401b000000840000001d000000804000001c000000802008001b000000802000801900000080200040120000008020000004000000800010401e00000080001000040000008000088018000000800008400a0000008000080003000000800001001e000000800000c0190000008000008016000000800000400a000000800000000d000000042008001d0000000400100015000000040008801d00000004000840060000000400080016000000040000c00900000004000080180000000400004013000000040000001800000000600000170000000040084019000000004008001c00000000400080050000000040004003000000004000000a000000002018001e000000002010401b0000000020100001000000002008c0120000000020088006000000002008401d00000000200800160000000020010019000000002000c0180000000020008015000000002000401e0000000020000008000000000020001a0000000000188011000000000018400e0000000000180007000000000010c00a000000000010801c0000000000104008000000000010001500000000000940140000000000090019000000000008c01600000000000880120000000000084007000000000008000e000000000001800c000000000001400d0000000000010015000000000000c015000000000000801800000000000040020000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_nar10 (face mode_nar10 9) x (unpackSPoly 70 0x80000800090000008000004014000000800000000e000000040000401b0000000400000006000000004000001c000000002000801900000000200040120000000020000004000000000010401e0000000000100002000000000008801c0000000000084016000000000008000e000000000001001e000000000000c017000000000000801a000000000000400a0000000000000007)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_nar10 (face mode_nar10 10) x (unpackSPoly 70 0x802000001b00000080000800040000008000008006000000800000400e000000800000000600000004000800090000000400004014000000040000000e00000000400000160000000020084019000000002008000c00000000200080090000000020004009000000000018001700000000001040020000000000100018000000000008c00f000000000008800f0000000000084016000000000008001d0000000000010003000000000000c01e000000000000801c00000000000040080000000000000013)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys034_reflection_balanced_complete_nar10_unit_ideal

theorem reject_nar10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c4 : y 4=0) (c7 : y 7=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_nar10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 2,y 3,y 5,y 6,y 8,y 9] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nar10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · rfl
    · exact c4
    · rfl
    · rfl
    · exact c7
    · rfl
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_nar10 x hz

#print axioms reject_nar10

end
end MultiplicationBudget.BReflection.Balanced
