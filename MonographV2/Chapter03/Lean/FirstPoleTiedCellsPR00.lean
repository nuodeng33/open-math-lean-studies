import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch08
import BReflection.TransferCerts.Batch02
import BReflection.TransferCerts.Batch01
import BReflection.TransferCerts.Batch12

/-! The specialized rows in region p imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_pdb11 : Mode := ⟨false,true,true,true⟩
def slot_pdb11 : Fin 11 → Fin (7+2) := ![2,1,1,3,4,5,6,1,1,7,8]

theorem consume_pdb11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pdb11 j) (chartVal x ∘ slot_pdb11)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=20) TransferCerts.sys043_reflection_balanced_complete_pdb11_orig x
  · intro raw hr
    simp only [TransferCerts.sys043_reflection_balanced_complete_pdb11_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_pdb11 (face mode_pdb11 0) x (unpackSPoly 20 0x4000400b0000000020004004000000002000000b000000000108000b00000000000040040000000000000016)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_pdb11 (face mode_pdb11 1) x (unpackSPoly 20 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_pdb11 (face mode_pdb11 2) x (unpackSPoly 20 0x1000001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_pdb11 (face mode_pdb11 3) x (unpackSPoly 20 0x20004002000000000100400300000000000800030000000000004004000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_pdb11 (face mode_pdb11 4) x (unpackSPoly 20 0x20004016)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_pdb11 (face mode_pdb11 5) x (unpackSPoly 20 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_pdb11 (face mode_pdb11 6) x (unpackSPoly 20 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_pdb11 (face mode_pdb11 7) x (unpackSPoly 20 0x10000000401b000000800000001b00000000200040120000000001080014000000000000401b0000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_pdb11 (face mode_pdb11 8) x (unpackSPoly 20 0x10000000001b000000800000001b000000040008001d000000000200000a000000000008001d0000000000004009000000000000001d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_pdb11 (face mode_pdb11 9) x (unpackSPoly 20 0x10000000001b000000040100001d000000000100001d0000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_pdb11 (face mode_pdb11 10) x (unpackSPoly 20 0x1000000800090000100000004014000010000000000a00000080010000090000008000000014000000042000401200000004010040190000000400080019000000040000401700000004000000090000000020004004000000000200001e000000000108001d00000000010040030000000001000009000000000008000300000000000040140000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys043_reflection_balanced_complete_pdb11_unit_ideal

theorem reject_pdb11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=1) (c2 : y 2=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_pdb11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 0,y 3,y 4,y 5,y 6,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pdb11 := by
    funext i
    fin_cases i
    · rfl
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
  exact consume_pdb11 x hz

#print axioms reject_pdb11

def mode_pdg00 : Mode := ⟨false,true,false,false⟩
def slot_pdg00 : Fin 11 → Fin (8+2) := ![2,0,1,3,1,4,5,6,7,8,9]

theorem consume_pdg00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pdg00 j) (chartVal x ∘ slot_pdg00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=86) TransferCerts.sys044_reflection_balanced_complete_pdg00_orig x
  · intro raw hr
    simp only [TransferCerts.sys044_reflection_balanced_complete_pdg00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_pdg00 (face mode_pdg00 0) x (unpackSPoly 86 0x8000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_pdg00 (face mode_pdg00 1) x (unpackSPoly 86 0x10000100001e00000004000800010000000003004017000000000208000c000000000200401600000000010800050000000001004002000000000008000200000000000040160000000000000015)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_pdg00 (face mode_pdg00 2) x (unpackSPoly 86 0x200000100001e0000000400000001000000000200000c00000000010000050000000000000002)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_pdg00 (face mode_pdg00 3) x (unpackSPoly 86 0x200000100400500000004000040030000000002004002000000000108001600000000010040060000000000080002000000000000401c)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_pdg00 (face mode_pdg00 4) x (unpackSPoly 86 0x21000000000020000000020080014000000000008001400000000000040030000000000000008)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_pdg00 (face mode_pdg00 5) x (unpackSPoly 86 0x400000000000100001080000000020000100000000004000000004008001e000000002008001d0000000020004009000000002000000a0000000000080017000000000000401e000000000000000a)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_pdg00 (face mode_pdg00 6) x (unpackSPoly 86 0x20080000000020002000000000004000000004000001e000000002000001d0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_pdg00 (face mode_pdg00 7) x (unpackSPoly 86 0x210000000001b000200800000401b000200002008001d000200000008001d0002000000004001000200000000000a000010002000001d000010000000001d00000080000800140000000040004019000000002008001b000000002000401c0000000000080006000000000000400e0000000000000011)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_pdg00 (face mode_pdg00 8) x (unpackSPoly 86 0x400000000001d000200002000001d000200000000001d000010800000001b000010004000001c0000100020000019000010000000001e000000802008001d000000800008001d0000008000004009000000800000000a00000000600040170000000040080019000000004000400500000000200800120000000020004019000000002000001d0000000000080014000000000000400c0000000000000003)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_pdg00 (face mode_pdg00 9) x (unpackSPoly 86 0x200800000001b000200004000001c0002000020000019000200000000001e000000802000001d000000800000001d000000004000001900000000200000120000000000000014)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_pdg00 (face mode_pdg00 10) x (unpackSPoly 86 0x4000000000014000210002000001b000210000000000600020080000800090002008000004014000200004000401600020000200800190002000020004009000200000008000f0002000000004003000200000000001e00001080000000090000100020000019000010000000000f0000008020004019000000800008001d0000008000004003000000004000400d0000000020080019000000002000401300000000000800180000000000004014000000000000000a)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys044_reflection_balanced_complete_pdg00_unit_ideal

theorem reject_pdg00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=1)
    (hz : ∀ j,evalTerms (face mode_pdg00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 8 then (![y 0,y 3,y 5,y 6,y 7,y 8,y 9,y 10] : Fin 8 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pdg00 := by
    funext i
    fin_cases i
    · rfl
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
  exact consume_pdg00 x hz

#print axioms reject_pdg00

def mode_pdg01 : Mode := ⟨false,true,false,true⟩
def slot_pdg01 : Fin 11 → Fin (7+2) := ![2,0,1,3,1,4,5,6,1,7,8]

theorem consume_pdg01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pdg01 j) (chartVal x ∘ slot_pdg01)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=12) TransferCerts.sys045_reflection_balanced_complete_pdg01_orig x
  · intro raw hr
    simp only [TransferCerts.sys045_reflection_balanced_complete_pdg01_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_pdg01 (face mode_pdg01 0) x (unpackSPoly 12 0x8000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_pdg01 (face mode_pdg01 1) x (unpackSPoly 12 0x800100001e00000004000800010000000003004017000000000208000c000000000200401600000000010800050000000001004002000000000008000200000000000040160000000000000015)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_pdg01 (face mode_pdg01 2) x (unpackSPoly 12 0x10000100001e0000000400000001000000000200000c00000000010000050000000000000002)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_pdg01 (face mode_pdg01 3) x (unpackSPoly 12 0x10000100400500000004000040030000000002004002000000000108001600000000010040060000000000080002000000000000401c)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_pdg01 (face mode_pdg01 5) x (unpackSPoly 12 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_pdg01 (face mode_pdg01 6) x (unpackSPoly 12 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_pdg01 (face mode_pdg01 7) x (unpackSPoly 12 0x10000000401b0000000000080014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_pdg01 (face mode_pdg01 8) x (unpackSPoly 12 0x800000001b000000002008001d000000000008001d0000000000004009000000000000000a)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_pdg01 (face mode_pdg01 9) x (unpackSPoly 12 0x10000000001b000000002000001d000000000000001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_pdg01 (face mode_pdg01 10) x (unpackSPoly 12 0x100000080009000010000000401400000080000000090000000020004019000000000008001d0000000000004003)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys045_reflection_balanced_complete_pdg01_unit_ideal

theorem reject_pdg01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_pdg01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 0,y 3,y 5,y 6,y 7,y 9,y 10] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pdg01 := by
    funext i
    fin_cases i
    · rfl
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
  exact consume_pdg01 x hz

#print axioms reject_pdg01

def mode_pdr00 : Mode := ⟨false,true,false,false⟩
def slot_pdr00 : Fin 11 → Fin (7+2) := ![2,0,1,3,0,4,5,6,7,8,1]

theorem consume_pdr00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pdr00 j) (chartVal x ∘ slot_pdr00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=7) (uFuel:=17) TransferCerts.sys046_reflection_balanced_complete_pdr00_orig x
  · intro raw hr
    simp only [TransferCerts.sys046_reflection_balanced_complete_pdr00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_pdr00 (face mode_pdr00 1) x (unpackSPoly 17 0x10000100001e00000004000800010000000003004017000000000208000c00000000020040160000000001080005000000000100400200000000000800020000000000004016)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_pdr00 (face mode_pdr00 2) x (unpackSPoly 17 0x100001e)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_pdr00 (face mode_pdr00 3) x (unpackSPoly 17 0x1004005)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_pdr00 (face mode_pdr00 4) x (unpackSPoly 17 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_pdr00 (face mode_pdr00 5) x (unpackSPoly 17 0x1080000000020000100000000004000000004008001e000000002008001d00000000200040090000000000080017000000000000401e0000000000000001)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_pdr00 (face mode_pdr00 6) x (unpackSPoly 17 0x80000000020000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_pdr00 (face mode_pdr00 7) x (unpackSPoly 17 0x10000000001b000000800000401b000000002008001d000000000008001d0000000000004001)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_pdr00 (face mode_pdr00 8) x (unpackSPoly 17 0x10800000001b000010004000001c0000100020000019000010000000001e000000802008001d000000800008001d0000008000004009000000006000401700000000400800190000000040004005000000002008001200000000200040190000000000080014000000000000400c000000000000001d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_pdr00 (face mode_pdr00 9) x (unpackSPoly 17 0x800000001b000000004000001c0000000020000019000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_pdr00 (face mode_pdr00 10) x (unpackSPoly 17 0x10002000001b000010000000000600000080000800090000008000004014000000004000401600000000200800190000000020004009000000000008000f0000000000004003)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys046_reflection_balanced_complete_pdr00_unit_ideal

theorem reject_pdr00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=0) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_pdr00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 7 then (![y 0,y 3,y 5,y 6,y 7,y 8,y 9] : Fin 7 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pdr00 := by
    funext i
    fin_cases i
    · rfl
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
  exact consume_pdr00 x hz

#print axioms reject_pdr00

end
end MultiplicationBudget.BReflection.Balanced
