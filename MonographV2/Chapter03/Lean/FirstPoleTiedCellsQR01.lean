import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch04
import BReflection.TransferCerts.Batch06
import BReflection.TransferCerts.Batch10
import BReflection.TransferCerts.Batch12

/-! The specialized rows in region q imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qdar00 : Mode := ⟨true,true,false,false⟩
def slot_qdar00 : Fin 11 → Fin (6+2) := ![1,0,1,2,0,3,4,5,6,7,1]

theorem consume_qdar00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdar00 j) (chartVal x ∘ slot_qdar00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=16) TransferCerts.sys066_reflection_balanced_complete_qdar00_orig x
  · intro raw hr
    simp only [TransferCerts.sys066_reflection_balanced_complete_qdar00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qdar00 (face mode_qdar00 1) x (unpackSPoly 16 0x800008001e00000000200040010000000000180017000000000010400c00000000001000160000000000084005000000000008000200000000000040020000000000000016)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qdar00 (face mode_qdar00 2) x (unpackSPoly 16 0x8001e)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qdar00 (face mode_qdar00 3) x (unpackSPoly 16 0x80005)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qdar00 (face mode_qdar00 4) x (unpackSPoly 16 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qdar00 (face mode_qdar00 5) x (unpackSPoly 16 0x84000000020000008000000004000000000200401e000000000100401d00000000010000090000000000004017000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qdar00 (face mode_qdar00 6) x (unpackSPoly 16 0x4000000020000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qdar00 (face mode_qdar00 7) x (unpackSPoly 16 0x800000001b000000040000001b000000000100401d000000000000401d0000000000000001)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qdar00 (face mode_qdar00 8) x (unpackSPoly 16 0x840000001b000000800200001c0000008001000019000000800000001e000000040100401d000000040000401d0000000400000009000000000300001700000000020040190000000002000005000000000100401200000000010000190000000000004014000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qdar00 (face mode_qdar00 9) x (unpackSPoly 16 0x40000001b000000000200001c0000000001000019000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qdar00 (face mode_qdar00 10) x (unpackSPoly 16 0x800100001b000000800000000600000004000040090000000400000014000000000200001600000000010040190000000001000009000000000000400f0000000000000003)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys066_reflection_balanced_complete_qdar00_unit_ideal

theorem reject_qdar00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=0) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qdar00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 3,y 5,y 6,y 7,y 8,y 9] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdar00 := by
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
    · exact c10
  rw [he] at hz
  exact consume_qdar00 x hz

#print axioms reject_qdar00

def mode_qdar10 : Mode := ⟨true,true,true,false⟩
def slot_qdar10 : Fin 11 → Fin (5+2) := ![1,0,1,2,0,3,4,1,5,6,1]

theorem consume_qdar10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdar10 j) (chartVal x ∘ slot_qdar10)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=16) TransferCerts.sys067_reflection_balanced_complete_qdar10_orig x
  · intro raw hr
    simp only [TransferCerts.sys067_reflection_balanced_complete_qdar10_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qdar10 (face mode_qdar10 1) x (unpackSPoly 16 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qdar10 (face mode_qdar10 4) x (unpackSPoly 16 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qdar10 (face mode_qdar10 5) x (unpackSPoly 16 0x4200000020000000400000004000000000200401e000000000100401d00000000010000090000000000004017000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qdar10 (face mode_qdar10 6) x (unpackSPoly 16 0x200000020000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qdar10 (face mode_qdar10 7) x (unpackSPoly 16 0x40000001b000000002000001b000000000100401d000000000000401d0000000000000001)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qdar10 (face mode_qdar10 8) x (unpackSPoly 16 0x42000001b000000040200001c0000000401000019000000040000001e000000002100401d000000002000401d0000000020000009000000000300001700000000020040190000000002000005000000000100401200000000010000190000000000004014000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qdar10 (face mode_qdar10 9) x (unpackSPoly 16 0x2000001b000000000200001c0000000001000019000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qdar10 (face mode_qdar10 10) x (unpackSPoly 16 0x40100001b000000040000000600000000200040090000000020000014000000000200001600000000010040190000000001000009000000000000400f0000000000000003)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys067_reflection_balanced_complete_qdar10_unit_ideal

theorem reject_qdar10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=0) (c7 : y 7=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qdar10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 5,y 6,y 8,y 9] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdar10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · rfl
    · rfl
    · exact c7
    · rfl
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qdar10 x hz

#print axioms reject_qdar10

def mode_qdfb00 : Mode := ⟨true,true,false,false⟩
def slot_qdfb00 : Fin 11 → Fin (7+2) := ![0,1,1,1,2,3,4,5,6,7,8]

theorem consume_qdfb00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdfb00 j) (chartVal x ∘ slot_qdfb00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=52) TransferCerts.sys068_reflection_balanced_complete_qdfb00_orig x
  · intro raw hr
    simp only [TransferCerts.sys068_reflection_balanced_complete_qdfb00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qdfb00 (face mode_qdfb00 0) x (unpackSPoly 52 0x400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qdfb00 (face mode_qdfb00 1) x (unpackSPoly 52 0x800008001e0000000020000001000000000010000c00000000000800050000000000000002)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qdfb00 (face mode_qdfb00 2) x (unpackSPoly 52 0x10000008001e00000000200040010000000000180017000000000010400c00000000001000160000000000084005000000000008000200000000000040020000000000000016)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qdfb00 (face mode_qdfb00 3) x (unpackSPoly 52 0x800008000500000000200000030000000000100002000000000008401600000000000800060000000000004002000000000000001c)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qdfb00 (face mode_qdfb00 4) x (unpackSPoly 52 0x108000000002000000000100401400000000000040140000000000000003)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qdfb00 (face mode_qdfb00 5) x (unpackSPoly 52 0x84000000020000008000000004000000000200001e000000000100001d0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qdfb00 (face mode_qdfb00 6) x (unpackSPoly 52 0x1004000000020000100000000004000000000200401e000000000100401d00000000010000090000000000004017000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qdfb00 (face mode_qdfb00 7) x (unpackSPoly 52 0x10800000001b000010000100001d000010000000001d000000840000001b000000800100401d000000800000401d000000800000000100000004000040140000000002000019000000000100401b000000000100001c0000000000004006000000000000000e)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qdfb00 (face mode_qdfb00 8) x (unpackSPoly 52 0x840000001b000000800200001c0000008001000019000000800000001e000000040100001d000000040000001d000000000200001900000000010000120000000000000014)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qdfb00 (face mode_qdfb00 9) x (unpackSPoly 52 0x10040000001b000010000200001c0000100001000019000010000000001e000000040100401d000000040000401d0000000400000009000000000300001700000000020040190000000002000005000000000100401200000000010000190000000000004014000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qdfb00 (face mode_qdfb00 10) x (unpackSPoly 52 0x10800100001b000010800000000600001004000000090000100001000019000010000000000f00000084000040090000008400000014000000800200001600000080010040190000008001000009000000800000400f00000080000000030000000401000019000000040000401d0000000400000003000000000200000d0000000001004019000000000100001300000000000040180000000000000014)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys068_reflection_balanced_complete_qdfb00_unit_ideal

theorem reject_qdfb00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=1) (c3 : y 3=1)
    (hz : ∀ j,evalTerms (face mode_qdfb00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 4,y 5,y 6,y 7,y 8,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdfb00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qdfb00 x hz

#print axioms reject_qdfb00

def mode_qdfb01 : Mode := ⟨true,true,false,true⟩
def slot_qdfb01 : Fin 11 → Fin (6+2) := ![0,1,1,1,2,3,4,5,1,6,7]

theorem consume_qdfb01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdfb01 j) (chartVal x ∘ slot_qdfb01)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=11) TransferCerts.sys069_reflection_balanced_complete_qdfb01_orig x
  · intro raw hr
    simp only [TransferCerts.sys069_reflection_balanced_complete_qdfb01_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qdfb01 (face mode_qdfb01 0) x (unpackSPoly 11 0x400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qdfb01 (face mode_qdfb01 1) x (unpackSPoly 11 0x40008001e0000000020000001000000000010000c00000000000800050000000000000002)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qdfb01 (face mode_qdfb01 2) x (unpackSPoly 11 0x800008001e00000000200040010000000000180017000000000010400c00000000001000160000000000084005000000000008000200000000000040020000000000000016)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qdfb01 (face mode_qdfb01 3) x (unpackSPoly 11 0x40008000500000000200000030000000000100002000000000008401600000000000800060000000000004002000000000000001c)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qdfb01 (face mode_qdfb01 5) x (unpackSPoly 11 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qdfb01 (face mode_qdfb01 6) x (unpackSPoly 11 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qdfb01 (face mode_qdfb01 7) x (unpackSPoly 11 0x40000001b0000000000004014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qdfb01 (face mode_qdfb01 8) x (unpackSPoly 11 0x40000001b000000000100001d000000000000001d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qdfb01 (face mode_qdfb01 9) x (unpackSPoly 11 0x800000001b000000000100401d000000000000401d0000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qdfb01 (face mode_qdfb01 10) x (unpackSPoly 11 0x8000000009000000040000400900000004000000140000000001000019000000000000401d0000000000000003)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys069_reflection_balanced_complete_qdfb01_unit_ideal

theorem reject_qdfb01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=1) (c3 : y 3=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qdfb01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 4,y 5,y 6,y 7,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdfb01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qdfb01 x hz

#print axioms reject_qdfb01

def mode_qdfr00 : Mode := ⟨true,true,false,false⟩
def slot_qdfr00 : Fin 11 → Fin (5+2) := ![0,0,1,1,0,2,3,4,5,6,1]

theorem consume_qdfr00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdfr00 j) (chartVal x ∘ slot_qdfr00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=11) TransferCerts.sys070_reflection_balanced_complete_qdfr00_orig x
  · intro raw hr
    simp only [TransferCerts.sys070_reflection_balanced_complete_qdfr00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qdfr00 (face mode_qdfr00 1) x (unpackSPoly 11 0x40000401e0000000001000001000000000000800c00000000000040050000000000000002)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qdfr00 (face mode_qdfr00 2) x (unpackSPoly 11 0x401e)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qdfr00 (face mode_qdfr00 4) x (unpackSPoly 11 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qdfr00 (face mode_qdfr00 5) x (unpackSPoly 11 0x4200000020000000400000004000000000010001e000000000008001d0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qdfr00 (face mode_qdfr00 6) x (unpackSPoly 11 0x200000020000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qdfr00 (face mode_qdfr00 7) x (unpackSPoly 11 0x40000001b000000000008001d000000000000001d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qdfr00 (face mode_qdfr00 8) x (unpackSPoly 11 0x42000001b000000040010001c0000000400080019000000040000001e000000002008001d000000002000001d000000000010001900000000000800120000000000000014)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qdfr00 (face mode_qdfr00 9) x (unpackSPoly 11 0x2000001b000000000010001c0000000000080019000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qdfr00 (face mode_qdfr00 10) x (unpackSPoly 11 0x40008001b000000040000000600000000200000090000000000080019000000000000000f)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys070_reflection_balanced_complete_qdfr00_unit_ideal

theorem reject_qdfr00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=1) (c4 : y 4=0) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_qdfr00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 5,y 6,y 7,y 8,y 9] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdfr00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qdfr00 x hz

#print axioms reject_qdfr00

end
end MultiplicationBudget.BReflection.Balanced
