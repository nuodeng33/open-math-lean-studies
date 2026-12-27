import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch11
import BReflection.TransferCerts.Batch08
import BReflection.TransferCerts.Batch04
import BReflection.TransferCerts.Batch14

/-! The specialized rows in region q imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qdab01 : Mode := ⟨true,true,false,true⟩
def slot_qdab01 : Fin 11 → Fin (7+2) := ![1,1,1,2,3,4,5,6,1,7,8]

theorem consume_qdab01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdab01 j) (chartVal x ∘ slot_qdab01)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=20) TransferCerts.sys061_reflection_balanced_complete_qdab01_orig x
  · intro raw hr
    simp only [TransferCerts.sys061_reflection_balanced_complete_qdab01_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qdab01 (face mode_qdab01 0) x (unpackSPoly 20 0x200000b0000000001000004000000000008400b0000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qdab01 (face mode_qdab01 1) x (unpackSPoly 20 0x800100001e00000004000040010000000003000017000000000200400c00000000020000160000000001004005000000000100000200000000000040020000000000000016)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qdab01 (face mode_qdab01 2) x (unpackSPoly 20 0x10000100001e00000004000800010000000003000017000000000208000c00000000020000160000000001080005000000000100000200000000000800020000000000000016)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qdab01 (face mode_qdab01 3) x (unpackSPoly 20 0x10000100000500000080010000050000000401000002000000040008000300000004000040030000000400000004000000000300000900000000020800020000000002004002000000000200000e000000000108401600000000010800060000000001004006000000000100000f0000000000084002000000000008001c000000000000401c000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qdab01 (face mode_qdab01 4) x (unpackSPoly 20 0x1000016)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qdab01 (face mode_qdab01 5) x (unpackSPoly 20 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qdab01 (face mode_qdab01 6) x (unpackSPoly 20 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qdab01 (face mode_qdab01 7) x (unpackSPoly 20 0x10000000001b000000800000001b00000000010000120000000000084014000000000000001b)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qdab01 (face mode_qdab01 8) x (unpackSPoly 20 0x800000001b000000002000401d000000000000401d0000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qdab01 (face mode_qdab01 9) x (unpackSPoly 20 0x10000000001b000000002008001d000000000008001d0000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qdab01 (face mode_qdab01 10) x (unpackSPoly 20 0x10000000400900001000000000140000008000080009000000800000001400000000210000120000000020080019000000002000401900000000200000170000000001000004000000000008401d000000000008000300000000000040030000000000000014)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys061_reflection_balanced_complete_qdab01_unit_ideal

theorem reject_qdab01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qdab01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 3,y 4,y 5,y 6,y 7,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdab01 := by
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
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qdab01 x hz

#print axioms reject_qdab01

def mode_qdab10 : Mode := ⟨true,true,true,false⟩
def slot_qdab10 : Fin 11 → Fin (7+2) := ![1,1,1,2,3,4,5,1,6,7,8]

theorem consume_qdab10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdab10 j) (chartVal x ∘ slot_qdab10)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=41) TransferCerts.sys062_reflection_balanced_complete_qdab10_orig x
  · intro raw hr
    simp only [TransferCerts.sys062_reflection_balanced_complete_qdab10_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qdab10 (face mode_qdab10 0) x (unpackSPoly 41 0x200000b0000000001000004000000000008400b0000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qdab10 (face mode_qdab10 1) x (unpackSPoly 41 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qdab10 (face mode_qdab10 2) x (unpackSPoly 41 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qdab10 (face mode_qdab10 3) x (unpackSPoly 41 0x1000002000000000008000300000000000040030000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qdab10 (face mode_qdab10 4) x (unpackSPoly 41 0x10800000000200000004010000160000000020084014000000002000001b000000000100000d0000000000084014000000000008000300000000000040030000000000000008)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qdab10 (face mode_qdab10 5) x (unpackSPoly 41 0x84000000020000008000000004000000004000401e000000002000401d00000000200000090000000000004017000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qdab10 (face mode_qdab10 6) x (unpackSPoly 41 0x1004000000020000100000000004000000004008001e000000002008001d00000000200000090000000000080017000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qdab10 (face mode_qdab10 7) x (unpackSPoly 41 0x10800000001b000010040000001b000010002000401d000010000000401d0000100000000001000000840000001b000000802008001d000000800008001d000000800000000100000004010000120000000400084014000000040000001b000000004100001d00000000400800190000000040004019000000004000001b000000002100001b000000002008401b000000002008001c000000002000401c00000000010000140000000000084006000000000008000e000000000000400e0000000000000001)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qdab10 (face mode_qdab10 8) x (unpackSPoly 41 0x840000001b000000804000001c0000008020000019000000800000001e000000042000401d000000040000401d0000000400000009000000006000001700000000400040190000000040000005000000002000401200000000200000190000000000004014000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qdab10 (face mode_qdab10 9) x (unpackSPoly 41 0x10040000001b000010004000001c0000100020000019000010000000001e000000042008001d000000040008001d0000000400000009000000006000001700000000400800190000000040000005000000002008001200000000200000190000000000080014000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qdab10 (face mode_qdab10 10) x (unpackSPoly 41 0x10802000001b000010800000000600001004000040090000100400000014000010004000001600001000200040190000100020000009000010000000400f000010000000000300000084000800090000008400000014000000804000001600000080200800190000008020000009000000800008000f000000800000000300000004210000120000000420080019000000042000401900000004200000170000000401000004000000040008401d00000004000800030000000400004003000000040000001400000000600000170000000041000019000000004008000d000000004000400d000000004000000e000000002100001e000000002008401900000000200800130000000020004013000000000100000b0000000000084018000000000008001400000000000040140000000000000010)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys062_reflection_balanced_complete_qdab10_unit_ideal

theorem reject_qdab10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_qdab10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 3,y 4,y 5,y 6,y 8,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdab10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c7
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qdab10 x hz

#print axioms reject_qdab10

def mode_qdab11 : Mode := ⟨true,true,true,true⟩
def slot_qdab11 : Fin 11 → Fin (6+2) := ![1,1,1,2,3,4,5,1,1,6,7]

theorem consume_qdab11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdab11 j) (chartVal x ∘ slot_qdab11)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=15) TransferCerts.sys063_reflection_balanced_complete_qdab11_orig x
  · intro raw hr
    simp only [TransferCerts.sys063_reflection_balanced_complete_qdab11_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qdab11 (face mode_qdab11 0) x (unpackSPoly 15 0x200000b0000000001000004000000000008400b0000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qdab11 (face mode_qdab11 1) x (unpackSPoly 15 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qdab11 (face mode_qdab11 2) x (unpackSPoly 15 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qdab11 (face mode_qdab11 3) x (unpackSPoly 15 0x1000002000000000008000300000000000040030000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qdab11 (face mode_qdab11 4) x (unpackSPoly 15 0x1000016)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qdab11 (face mode_qdab11 5) x (unpackSPoly 15 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qdab11 (face mode_qdab11 6) x (unpackSPoly 15 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qdab11 (face mode_qdab11 7) x (unpackSPoly 15 0x800000001b000000040000001b00000000010000120000000000084014000000000000001b)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qdab11 (face mode_qdab11 8) x (unpackSPoly 15 0x40000001b000000002000401d000000000000401d0000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qdab11 (face mode_qdab11 9) x (unpackSPoly 15 0x800000001b000000002008001d000000000008001d0000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qdab11 (face mode_qdab11 10) x (unpackSPoly 15 0x800000400900000080000000140000000400080009000000040000001400000000210000120000000020080019000000002000401900000000200000170000000001000004000000000008401d000000000008000300000000000040030000000000000014)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys063_reflection_balanced_complete_qdab11_unit_ideal

theorem reject_qdab11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qdab11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 3,y 4,y 5,y 6,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdab11 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c7
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qdab11 x hz

#print axioms reject_qdab11

def mode_qdag00 : Mode := ⟨true,true,false,false⟩
def slot_qdag00 : Fin 11 → Fin (7+2) := ![1,0,1,2,1,3,4,5,6,7,8]

theorem consume_qdag00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdag00 j) (chartVal x ∘ slot_qdag00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=49) TransferCerts.sys064_reflection_balanced_complete_qdag00_orig x
  · intro raw hr
    simp only [TransferCerts.sys064_reflection_balanced_complete_qdag00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qdag00 (face mode_qdag00 0) x (unpackSPoly 49 0x400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qdag00 (face mode_qdag00 1) x (unpackSPoly 49 0x800008001e00000000200040010000000000180017000000000010400c00000000001000160000000000084005000000000008000200000000000040020000000000000016)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qdag00 (face mode_qdag00 2) x (unpackSPoly 49 0x10000008001e0000000020000001000000000010000c00000000000800050000000000000002)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qdag00 (face mode_qdag00 3) x (unpackSPoly 49 0x10000008000500000000200000030000000000100002000000000008401600000000000800060000000000004002000000000000001c)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qdag00 (face mode_qdag00 4) x (unpackSPoly 49 0x108000000002000000000100401400000000000040140000000000000003)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qdag00 (face mode_qdag00 5) x (unpackSPoly 49 0x84000000020000008000000004000000000200401e000000000100401d00000000010000090000000000004017000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qdag00 (face mode_qdag00 6) x (unpackSPoly 49 0x1004000000020000100000000004000000000200001e000000000100001d0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qdag00 (face mode_qdag00 7) x (unpackSPoly 49 0x10800000001b000010040000001b000010000100401d000010000000401d0000100000000001000000800100001d000000800000001d00000004000040140000000002000019000000000100401b000000000100001c0000000000004006000000000000000e)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qdag00 (face mode_qdag00 8) x (unpackSPoly 49 0x840000001b000000800200001c0000008001000019000000800000001e000000040100401d000000040000401d0000000400000009000000000300001700000000020040190000000002000005000000000100401200000000010000190000000000004014000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qdag00 (face mode_qdag00 9) x (unpackSPoly 49 0x10040000001b000010000200001c0000100001000019000010000000001e000000040100001d000000040000001d000000000200001900000000010000120000000000000014)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qdag00 (face mode_qdag00 10) x (unpackSPoly 49 0x10800100001b000010800000000600001004000040090000100400000014000010000200001600001000010040190000100001000009000010000000400f000010000000000300000084000000090000008001000019000000800000000f0000000401000019000000040000401d0000000400000003000000000200000d0000000001004019000000000100001300000000000040180000000000000014)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys064_reflection_balanced_complete_qdag00_unit_ideal

theorem reject_qdag00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=1)
    (hz : ∀ j,evalTerms (face mode_qdag00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 3,y 5,y 6,y 7,y 8,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdag00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qdag00 x hz

#print axioms reject_qdag00

def mode_qdag01 : Mode := ⟨true,true,false,true⟩
def slot_qdag01 : Fin 11 → Fin (6+2) := ![1,0,1,2,1,3,4,5,1,6,7]

theorem consume_qdag01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdag01 j) (chartVal x ∘ slot_qdag01)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=11) TransferCerts.sys065_reflection_balanced_complete_qdag01_orig x
  · intro raw hr
    simp only [TransferCerts.sys065_reflection_balanced_complete_qdag01_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qdag01 (face mode_qdag01 0) x (unpackSPoly 11 0x400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qdag01 (face mode_qdag01 1) x (unpackSPoly 11 0x40008001e00000000200040010000000000180017000000000010400c00000000001000160000000000084005000000000008000200000000000040020000000000000016)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qdag01 (face mode_qdag01 2) x (unpackSPoly 11 0x800008001e0000000020000001000000000010000c00000000000800050000000000000002)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qdag01 (face mode_qdag01 3) x (unpackSPoly 11 0x800008000500000000200000030000000000100002000000000008401600000000000800060000000000004002000000000000001c)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qdag01 (face mode_qdag01 5) x (unpackSPoly 11 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qdag01 (face mode_qdag01 6) x (unpackSPoly 11 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qdag01 (face mode_qdag01 7) x (unpackSPoly 11 0x800000001b0000000000004014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qdag01 (face mode_qdag01 8) x (unpackSPoly 11 0x40000001b000000000100401d000000000000401d0000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qdag01 (face mode_qdag01 9) x (unpackSPoly 11 0x800000001b000000000100001d000000000000001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qdag01 (face mode_qdag01 10) x (unpackSPoly 11 0x8000004009000000800000001400000004000000090000000001000019000000000000401d0000000000000003)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys065_reflection_balanced_complete_qdag01_unit_ideal

theorem reject_qdag01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qdag01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 3,y 5,y 6,y 7,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdag01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · rfl
    · rfl
    · rfl
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qdag01 x hz

#print axioms reject_qdag01

end
end MultiplicationBudget.BReflection.Balanced
