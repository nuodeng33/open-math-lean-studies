import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch10
import BReflection.TransferCerts.Batch12
import BReflection.TransferCerts.Batch11

/-! The specialized rows in region p imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_pxb11 : Mode := ⟨false,true,true,true⟩
def slot_pxb11 : Fin 11 → Fin (6+2) := ![2,1,0,3,4,1,5,1,1,6,7]

theorem consume_pxb11 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pxb11 j) (chartVal x ∘ slot_pxb11)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=10) TransferCerts.sys056_reflection_balanced_complete_pxb11_orig x
  · intro raw hr
    simp only [TransferCerts.sys056_reflection_balanced_complete_pxb11_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_pxb11 (face mode_pxb11 0) x (unpackSPoly 10 0x108000b000000000000400b000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_pxb11 (face mode_pxb11 1) x (unpackSPoly 10 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_pxb11 (face mode_pxb11 2) x (unpackSPoly 10 0x1000001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_pxb11 (face mode_pxb11 3) x (unpackSPoly 10 0x100400300000000000800030000000000004002000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_pxb11 (face mode_pxb11 4) x (unpackSPoly 10 0x4016)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_pxb11 (face mode_pxb11 5) x (unpackSPoly 10 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_pxb11 (face mode_pxb11 6) x (unpackSPoly 10 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_pxb11 (face mode_pxb11 7) x (unpackSPoly 10 0x800000401b000000040000001b0000000001080014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_pxb11 (face mode_pxb11 8) x (unpackSPoly 10 0x800000001b000000002008001d000000000200000a)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_pxb11 (face mode_pxb11 9) x (unpackSPoly 10 0x2100001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_pxb11 (face mode_pxb11 10) x (unpackSPoly 10 0x8000080009000000800000000a00000004010000090000000021004019000000002008001900000000200040120000000020000009000000000200001e)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys056_reflection_balanced_complete_pxb11_unit_ideal

theorem reject_pxb11 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=1) (c7 : y 7=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_pxb11 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 0,y 3,y 4,y 6,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pxb11 := by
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
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_pxb11 x hz

#print axioms reject_pxb11

def mode_pxg01 : Mode := ⟨false,true,false,true⟩
def slot_pxg01 : Fin 11 → Fin (6+2) := ![2,0,0,3,1,1,4,5,1,6,7]

theorem consume_pxg01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pxg01 j) (chartVal x ∘ slot_pxg01)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=7) TransferCerts.sys058_reflection_balanced_complete_pxg01_orig x
  · intro raw hr
    simp only [TransferCerts.sys058_reflection_balanced_complete_pxg01_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_pxg01 (face mode_pxg01 0) x (unpackSPoly 7 0x8000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_pxg01 (face mode_pxg01 1) x (unpackSPoly 7 0x40000001e0000000020080001000000000008000c00000000000040170000000000000015)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_pxg01 (face mode_pxg01 2) x (unpackSPoly 7 0x800000001e0000000020000001000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_pxg01 (face mode_pxg01 3) x (unpackSPoly 7 0x8000004005000000002000400300000000000800160000000000004002)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_pxg01 (face mode_pxg01 5) x (unpackSPoly 7 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_pxg01 (face mode_pxg01 6) x (unpackSPoly 7 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_pxg01 (face mode_pxg01 7) x (unpackSPoly 7 0x800000401b0000000000080014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_pxg01 (face mode_pxg01 8) x (unpackSPoly 7 0x108001d000000000000000a)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_pxg01 (face mode_pxg01 9) x (unpackSPoly 7 0x100001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_pxg01 (face mode_pxg01 10) x (unpackSPoly 7 0x800008000900000004000000090000000001004019)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys058_reflection_balanced_complete_pxg01_unit_ideal

theorem reject_pxg01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_pxg01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 0,y 3,y 6,y 7,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pxg01 := by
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
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_pxg01 x hz

#print axioms reject_pxg01

def mode_pxr10 : Mode := ⟨false,true,true,false⟩
def slot_pxr10 : Fin 11 → Fin (5+2) := ![2,0,0,3,0,1,4,1,5,6,1]

theorem consume_pxr10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_pxr10 j) (chartVal x ∘ slot_pxr10)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=5) TransferCerts.sys059_reflection_balanced_complete_pxr10_orig x
  · intro raw hr
    simp only [TransferCerts.sys059_reflection_balanced_complete_pxr10_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_pxr10 (face mode_pxr10 1) x (unpackSPoly 5 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_pxr10 (face mode_pxr10 4) x (unpackSPoly 5 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_pxr10 (face mode_pxr10 5) x (unpackSPoly 5 0x420000002000000000208001e0000000000000001)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_pxr10 (face mode_pxr10 6) x (unpackSPoly 5 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_pxr10 (face mode_pxr10 7) x (unpackSPoly 5 0x2000401b000000000108001d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_pxr10 (face mode_pxr10 8) x (unpackSPoly 5 0x40200001c000000002108001d0000000003004017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_pxr10 (face mode_pxr10 9) x (unpackSPoly 5 0x200001c)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_pxr10 (face mode_pxr10 10) x (unpackSPoly 5 0x40100001b00000000200800090000000002004016)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys059_reflection_balanced_complete_pxr10_unit_ideal

theorem reject_pxr10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=1) (c7 : y 7=1) (c10 : y 10=1)
    (hz : ∀ j,evalTerms (face mode_pxr10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 0,y 3,y 6,y 8,y 9] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_pxr10 := by
    funext i
    fin_cases i
    · rfl
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · rfl
    · exact c7
    · rfl
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_pxr10 x hz

#print axioms reject_pxr10

end
end MultiplicationBudget.BReflection.Balanced
