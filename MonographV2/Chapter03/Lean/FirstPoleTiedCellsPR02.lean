import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch05
import BReflection.TransferCerts.Batch12
import BReflection.TransferCerts.Batch04

/-! The specialized rows in region p imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_ptb11 : Mode := ⟨false,true,true,true⟩
def slot_ptb11 : Fin 11 → Fin (5+2) := ![2,1,0,3,4,0,1,1,1,5,6]

theorem consume_ptb11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_ptb11 j) (chartVal x ∘ slot_ptb11)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=9) TransferCerts.sys051_reflection_balanced_complete_ptb11_orig x
  · intro raw hr
    simp only [TransferCerts.sys051_reflection_balanced_complete_ptb11_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_ptb11 (face mode_ptb11 0) x (unpackSPoly 9 0x108000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_ptb11 (face mode_ptb11 1) x (unpackSPoly 9 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_ptb11 (face mode_ptb11 2) x (unpackSPoly 9 0x1000001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_ptb11 (face mode_ptb11 3) x (unpackSPoly 9 0x10040030000000000080003000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_ptb11 (face mode_ptb11 5) x (unpackSPoly 9 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_ptb11 (face mode_ptb11 6) x (unpackSPoly 9 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_ptb11 (face mode_ptb11 7) x (unpackSPoly 9 0x40000401b000000002000001b0000000001080014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_ptb11 (face mode_ptb11 8) x (unpackSPoly 9 0x40000001b000000000200000a000000000008001d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_ptb11 (face mode_ptb11 9) x (unpackSPoly 9 0x100001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_ptb11 (face mode_ptb11 10) x (unpackSPoly 9 0x400080009000000040000000a0000000021000009000000000200001e000000000100401900000000000800190000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys051_reflection_balanced_complete_ptb11_unit_ideal

theorem reject_ptb11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_ptb11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 0,y 3,y 4,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_ptb11 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · rfl
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_ptb11 x hz

#print axioms reject_ptb11

def mode_ptg00 : Mode := ⟨false,true,false,false⟩
def slot_ptg00 : Fin 11 → Fin (6+2) := ![2,0,0,3,1,0,1,4,5,6,7]

theorem consume_ptg00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_ptg00 j) (chartVal x ∘ slot_ptg00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=8) TransferCerts.sys052_reflection_balanced_complete_ptg00_orig x
  · intro raw hr
    simp only [TransferCerts.sys052_reflection_balanced_complete_ptg00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_ptg00 (face mode_ptg00 0) x (unpackSPoly 8 0x8000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_ptg00 (face mode_ptg00 1) x (unpackSPoly 8 0x10800010000000000000015)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_ptg00 (face mode_ptg00 2) x (unpackSPoly 8 0x1000001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_ptg00 (face mode_ptg00 3) x (unpackSPoly 8 0x1004003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_ptg00 (face mode_ptg00 4) x (unpackSPoly 8 0x840000000200000000000800140000000000000008)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_ptg00 (face mode_ptg00 5) x (unpackSPoly 8 0x100000000010000000420000002000000000008001e000000000000000a)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_ptg00 (face mode_ptg00 6) x (unpackSPoly 8 0x8020000002000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_ptg00 (face mode_ptg00 7) x (unpackSPoly 8 0x802000401b000000800008001d000000800000000a000000040000001d00000000200800140000000000004019)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_ptg00 (face mode_ptg00 8) x (unpackSPoly 8 0x800000001d000000040000001c000000002008001d000000002000000a0000000000004017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_ptg00 (face mode_ptg00 9) x (unpackSPoly 8 0x800000001c000000002000001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_ptg00 (face mode_ptg00 10) x (unpackSPoly 8 0x10000000014000000840000001b0000008020080009000000800000401600000004200000090000000020004019)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys052_reflection_balanced_complete_ptg00_unit_ideal

theorem reject_ptg00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1)
    (hz : ∀ j,evalTerms (face mode_ptg00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 0,y 3,y 7,y 8,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_ptg00 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · exact c6
    · rfl
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_ptg00 x hz

#print axioms reject_ptg00

def mode_pxb01 : Mode := ⟨false,true,false,true⟩
def slot_pxb01 : Fin 11 → Fin (7+2) := ![2,1,0,3,4,1,5,6,1,7,8]

theorem consume_pxb01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pxb01 j) (chartVal x ∘ slot_pxb01)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=15) TransferCerts.sys054_reflection_balanced_complete_pxb01_orig x
  · intro raw hr
    simp only [TransferCerts.sys054_reflection_balanced_complete_pxb01_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_pxb01 (face mode_pxb01 0) x (unpackSPoly 15 0x108000b000000000000400b000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_pxb01 (face mode_pxb01 1) x (unpackSPoly 15 0x800000001e00000004000800010000000002000015000000000008000c0000000000004017000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_pxb01 (face mode_pxb01 2) x (unpackSPoly 15 0x10000000001e0000000401000001000000000100000c0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_pxb01 (face mode_pxb01 3) x (unpackSPoly 15 0x1000000040050000008000000005000000040100400300000004000800030000000400004002000000040000000b000000000200000100000000010800160000000001004002000000000100000b000000000008000200000000000040090000000000000007)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_pxb01 (face mode_pxb01 4) x (unpackSPoly 15 0x4016)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_pxb01 (face mode_pxb01 5) x (unpackSPoly 15 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_pxb01 (face mode_pxb01 6) x (unpackSPoly 15 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_pxb01 (face mode_pxb01 7) x (unpackSPoly 15 0x10000000401b000000800000001b0000000001080014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_pxb01 (face mode_pxb01 8) x (unpackSPoly 15 0x10000000001b000000002008001d000000000200000a)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_pxb01 (face mode_pxb01 9) x (unpackSPoly 15 0x2100001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_pxb01 (face mode_pxb01 10) x (unpackSPoly 15 0x100000080009000010000000000a00000080010000090000000021004019000000002008001900000000200040120000000020000009000000000200001e)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys054_reflection_balanced_complete_pxb01_unit_ideal

theorem reject_pxb01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_pxb01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 0,y 3,y 4,y 6,y 7,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pxb01 := by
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
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_pxb01 x hz

#print axioms reject_pxb01

def mode_pxb10 : Mode := ⟨false,true,true,false⟩
def slot_pxb10 : Fin 11 → Fin (7+2) := ![2,1,0,3,4,1,5,1,6,7,8]

theorem consume_pxb10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pxb10 j) (chartVal x ∘ slot_pxb10)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=17) TransferCerts.sys055_reflection_balanced_complete_pxb10_orig x
  · intro raw hr
    simp only [TransferCerts.sys055_reflection_balanced_complete_pxb10_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_pxb10 (face mode_pxb10 0) x (unpackSPoly 17 0x108000b000000000000400b000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_pxb10 (face mode_pxb10 1) x (unpackSPoly 17 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_pxb10 (face mode_pxb10 2) x (unpackSPoly 17 0x1000001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_pxb10 (face mode_pxb10 3) x (unpackSPoly 17 0x100400300000000000800030000000000004002000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_pxb10 (face mode_pxb10 4) x (unpackSPoly 17 0x108000000002000000040000401600000000210800140000000003000008)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_pxb10 (face mode_pxb10 5) x (unpackSPoly 17 0x2000000000010000008400000002000000004008001e000000002200000a)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_pxb10 (face mode_pxb10 6) x (unpackSPoly 17 0x100400000002000000004100001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_pxb10 (face mode_pxb10 7) x (unpackSPoly 17 0x20000000001d000010040000401b000010002008001d000010000200000a000000840000001b000000802100001d000000040108001400000000410040190000000040080019000000004000401d0000000040000014000000002200001d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_pxb10 (face mode_pxb10 8) x (unpackSPoly 17 0x10040000001b000010002100001d000000804000001c000000042008001d000000040200000a00000000600040170000000041000019)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_pxb10 (face mode_pxb10 9) x (unpackSPoly 17 0x10004000001c000000042100001d0000000060000017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_pxb10 (face mode_pxb10 10) x (unpackSPoly 17 0x200001000014000010802000001b0000100400080009000010040000000a00001000400040160000100021000019000000840100000900000080400000160000000421004019000000042008001900000004200040120000000420000009000000040200001e00000000600040170000000041000016)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys055_reflection_balanced_complete_pxb10_unit_ideal

theorem reject_pxb10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_pxb10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 0,y 3,y 4,y 6,y 8,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pxb10 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · rfl
    · exact c5
    · rfl
    · exact c7
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_pxb10 x hz

#print axioms reject_pxb10

end
end MultiplicationBudget.BReflection.Balanced
