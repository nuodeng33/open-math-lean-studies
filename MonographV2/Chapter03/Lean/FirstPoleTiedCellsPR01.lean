import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch10
import BReflection.TransferCerts.Batch09
import BReflection.TransferCerts.Batch12

/-! The specialized rows in region p imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_pdr10 : Mode := ⟨false,true,true,false⟩
def slot_pdr10 : Fin 11 → Fin (6+2) := ![2,0,1,3,0,4,5,1,6,7,1]

theorem consume_pdr10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pdr10 j) (chartVal x ∘ slot_pdr10)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=17) TransferCerts.sys047_reflection_balanced_complete_pdr10_orig x
  · intro raw hr
    simp only [TransferCerts.sys047_reflection_balanced_complete_pdr10_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_pdr10 (face mode_pdr10 1) x (unpackSPoly 17 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_pdr10 (face mode_pdr10 4) x (unpackSPoly 17 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_pdr10 (face mode_pdr10 5) x (unpackSPoly 17 0x84000000020000008000000004000000004008001e000000002008001d00000000200040090000000000080017000000000000401e0000000000000001)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_pdr10 (face mode_pdr10 6) x (unpackSPoly 17 0x4000000020000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_pdr10 (face mode_pdr10 7) x (unpackSPoly 17 0x800000001b000000040000401b000000002008001d000000000008001d0000000000004001)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_pdr10 (face mode_pdr10 8) x (unpackSPoly 17 0x840000001b000000804000001c0000008020000019000000800000001e000000042008001d000000040008001d0000000400004009000000006000401700000000400800190000000040004005000000002008001200000000200040190000000000080014000000000000400c000000000000001d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_pdr10 (face mode_pdr10 9) x (unpackSPoly 17 0x40000001b000000004000001c0000000020000019000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_pdr10 (face mode_pdr10 10) x (unpackSPoly 17 0x802000001b000000800000000600000004000800090000000400004014000000004000401600000000200800190000000020004009000000000008000f0000000000004003)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys047_reflection_balanced_complete_pdr10_unit_ideal

theorem reject_pdr10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=0) (c7 : y 7=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_pdr10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 0,y 3,y 5,y 6,y 8,y 9] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pdr10 := by
    funext i
    fin_cases i
    · rfl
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
  exact consume_pdr10 x hz

#print axioms reject_pdr10

def mode_ptb00 : Mode := ⟨false,true,false,false⟩
def slot_ptb00 : Fin 11 → Fin (7+2) := ![2,1,0,3,4,0,1,5,6,7,8]

theorem consume_ptb00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_ptb00 j) (chartVal x ∘ slot_ptb00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=19) TransferCerts.sys048_reflection_balanced_complete_ptb00_orig x
  · intro raw hr
    simp only [TransferCerts.sys048_reflection_balanced_complete_ptb00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_ptb00 (face mode_ptb00 0) x (unpackSPoly 19 0x108000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_ptb00 (face mode_ptb00 1) x (unpackSPoly 19 0x200800010000000002000015)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_ptb00 (face mode_ptb00 2) x (unpackSPoly 19 0x21000001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_ptb00 (face mode_ptb00 3) x (unpackSPoly 19 0x210040030000000020080003000000002000000b0000000002000001)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_ptb00 (face mode_ptb00 4) x (unpackSPoly 19 0x10800000000200000000030000080000000001080014)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_ptb00 (face mode_ptb00 5) x (unpackSPoly 19 0x2000000000010000008400000002000000000200000a000000000008001e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_ptb00 (face mode_ptb00 6) x (unpackSPoly 19 0x100400000002000000000100001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_ptb00 (face mode_ptb00 7) x (unpackSPoly 19 0x20000000001d000010040000401b000010000200000a000010000008001d000000840000001b000000800100001d0000000401080014000000000200001d000000000100401900000000000800190000000000000014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_ptb00 (face mode_ptb00 8) x (unpackSPoly 19 0x10040000001b000010000100001d000000800000001c000000040200000a000000040008001d00000000010000190000000000004017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_ptb00 (face mode_ptb00 9) x (unpackSPoly 19 0x10000000001c000000040100001d0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_ptb00 (face mode_ptb00 10) x (unpackSPoly 19 0x200001000014000010800000001b0000100400080009000010040000000a0000100001000019000010000000401600000084010000090000008000000016000000040200001e00000004010040190000000400080019000000040000000900000000010000160000000000004017)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys048_reflection_balanced_complete_ptb00_unit_ideal

theorem reject_ptb00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=0) (c6 : y 6=1)
    (hz : ∀ j,evalTerms (face mode_ptb00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 0,y 3,y 4,y 7,y 8,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_ptb00 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · rfl
    · exact c5
    · exact c6
    · rfl
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_ptb00 x hz

#print axioms reject_ptb00

def mode_ptb01 : Mode := ⟨false,true,false,true⟩
def slot_ptb01 : Fin 11 → Fin (6+2) := ![2,1,0,3,4,0,1,5,1,6,7]

theorem consume_ptb01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_ptb01 j) (chartVal x ∘ slot_ptb01)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=9) TransferCerts.sys049_reflection_balanced_complete_ptb01_orig x
  · intro raw hr
    simp only [TransferCerts.sys049_reflection_balanced_complete_ptb01_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_ptb01 (face mode_ptb01 0) x (unpackSPoly 9 0x108000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_ptb01 (face mode_ptb01 1) x (unpackSPoly 9 0x200800010000000002000015)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_ptb01 (face mode_ptb01 2) x (unpackSPoly 9 0x21000001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_ptb01 (face mode_ptb01 3) x (unpackSPoly 9 0x210040030000000020080003000000002000000b0000000002000001)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_ptb01 (face mode_ptb01 5) x (unpackSPoly 9 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_ptb01 (face mode_ptb01 6) x (unpackSPoly 9 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_ptb01 (face mode_ptb01 7) x (unpackSPoly 9 0x800000401b000000040000001b0000000001080014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_ptb01 (face mode_ptb01 8) x (unpackSPoly 9 0x800000001b000000000200000a000000000008001d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_ptb01 (face mode_ptb01 9) x (unpackSPoly 9 0x100001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_ptb01 (face mode_ptb01 10) x (unpackSPoly 9 0x8000080009000000800000000a0000000401000009000000000200001e000000000100401900000000000800190000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys049_reflection_balanced_complete_ptb01_unit_ideal

theorem reject_ptb01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_ptb01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 0,y 3,y 4,y 7,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_ptb01 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · rfl
    · exact c5
    · exact c6
    · rfl
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_ptb01 x hz

#print axioms reject_ptb01

def mode_ptb10 : Mode := ⟨false,true,true,false⟩
def slot_ptb10 : Fin 11 → Fin (6+2) := ![2,1,0,3,4,0,1,1,5,6,7]

theorem consume_ptb10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_ptb10 j) (chartVal x ∘ slot_ptb10)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=16) TransferCerts.sys050_reflection_balanced_complete_ptb10_orig x
  · intro raw hr
    simp only [TransferCerts.sys050_reflection_balanced_complete_ptb10_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_ptb10 (face mode_ptb10 0) x (unpackSPoly 16 0x108000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_ptb10 (face mode_ptb10 1) x (unpackSPoly 16 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_ptb10 (face mode_ptb10 2) x (unpackSPoly 16 0x1000001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_ptb10 (face mode_ptb10 3) x (unpackSPoly 16 0x10040030000000000080003000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_ptb10 (face mode_ptb10 4) x (unpackSPoly 16 0x840000000200000000030000080000000001080014)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_ptb10 (face mode_ptb10 5) x (unpackSPoly 16 0x100000000010000000420000002000000000200000a000000000008001e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_ptb10 (face mode_ptb10 6) x (unpackSPoly 16 0x8020000002000000000100001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_ptb10 (face mode_ptb10 7) x (unpackSPoly 16 0x1000000001d000000802000401b000000800200000a000000800008001d000000042000001b000000040100001d0000000021080014000000000200001d000000000100401900000000000800190000000000000014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_ptb10 (face mode_ptb10 8) x (unpackSPoly 16 0x802000001b000000800100001d000000040000001c000000002200000a000000002008001d00000000010000190000000000004017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_ptb10 (face mode_ptb10 9) x (unpackSPoly 16 0x800000001c000000002100001d0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_ptb10 (face mode_ptb10 10) x (unpackSPoly 16 0x10001000014000000840000001b0000008020080009000000802000000a0000008001000019000000800000401600000004210000090000000400000016000000002200001e00000000210040190000000020080019000000002000000900000000010000160000000000004017)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys050_reflection_balanced_complete_ptb10_unit_ideal

theorem reject_ptb10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_ptb10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 0,y 3,y 4,y 8,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_ptb10 := by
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
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_ptb10 x hz

#print axioms reject_ptb10

end
end MultiplicationBudget.BReflection.Balanced
