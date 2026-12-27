import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch08
import BReflection.TransferCerts.Batch03

/-! The specialized rows in region n imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_nsb10 : Mode := ⟨true,false,true,false⟩
def slot_nsb10 : Fin 11 → Fin (6+2) := ![0,1,2,0,3,4,5,1,6,1,7]

theorem consume_nsb10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nsb10 j) (chartVal x ∘ slot_nsb10)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=18) TransferCerts.sys039_reflection_balanced_complete_nsb10_orig x
  · intro raw hr
    simp only [TransferCerts.sys039_reflection_balanced_complete_nsb10_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_nsb10 (face mode_nsb10 2) x (unpackSPoly 18 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_nsb10 (face mode_nsb10 4) x (unpackSPoly 18 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_nsb10 (face mode_nsb10 5) x (unpackSPoly 18 0x400000002000000000000c004)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_nsb10 (face mode_nsb10 6) x (unpackSPoly 18 0x8400000002000000800000c004000000004008001e000000002008801d000000002000c0090000000000090017000000000001401e000000000000001c)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_nsb10 (face mode_nsb10 7) x (unpackSPoly 18 0x800000401b000000040000001b000000002008001d000000000008801d000000000000c001)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_nsb10 (face mode_nsb10 8) x (unpackSPoly 18 0x40000401b000000004000001c0000000020008019000000000001001e)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_nsb10 (face mode_nsb10 9) x (unpackSPoly 18 0x840000401b000000804000001c0000008020008019000000800001001e000000042008001d000000040008801d000000040000c009000000006000001700000000400840190000000040008005000000002008c01200000000200100190000000000094014000000000008001e000000000001800c0000000000004006)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_nsb10 (face mode_nsb10 10) x (unpackSPoly 18 0x802000001b000000800000800600000004000800090000000400004014000000004000001600000000200840190000000020008009000000000008c00f0000000000010003)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys039_reflection_balanced_complete_nsb10_unit_ideal

theorem reject_nsb10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c3 : y 3=0) (c7 : y 7=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_nsb10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 2,y 4,y 5,y 6,y 8,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nsb10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · rfl
    · rfl
    · rfl
    · exact c7
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_nsb10 x hz

#print axioms reject_nsb10

def mode_nsg00 : Mode := ⟨true,false,false,false⟩
def slot_nsg00 : Fin 11 → Fin (6+2) := ![0,0,2,0,1,3,4,5,6,1,7]

theorem consume_nsg00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_nsg00 j) (chartVal x ∘ slot_nsg00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=12) TransferCerts.sys040_reflection_balanced_complete_nsg00_orig x
  · intro raw hr
    simp only [TransferCerts.sys040_reflection_balanced_complete_nsg00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_nsg00 (face mode_nsg00 1) x (unpackSPoly 12 0x8001e)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_nsg00 (face mode_nsg00 2) x (unpackSPoly 12 0x800008001e0000000020000001000000000010000c00000000000840050000000000008002)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_nsg00 (face mode_nsg00 4) x (unpackSPoly 12 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_nsg00 (face mode_nsg00 5) x (unpackSPoly 12 0x400000002000000000000c004)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_nsg00 (face mode_nsg00 6) x (unpackSPoly 12 0x8400000002000000800000c004000000000200001e000000000100801d0000000000010017)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_nsg00 (face mode_nsg00 7) x (unpackSPoly 12 0x800000401b000000000100001d000000000000801d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_nsg00 (face mode_nsg00 8) x (unpackSPoly 12 0x40000401b000000000200001c0000000001008019000000000001001e)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_nsg00 (face mode_nsg00 9) x (unpackSPoly 12 0x840000401b000000800200001c0000008001008019000000800001001e000000040100001d000000040000801d0000000002004019000000000100c0120000000000014014000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_nsg00 (face mode_nsg00 10) x (unpackSPoly 12 0x800100001b000000800000800600000004000000090000000001004019000000000000c00f)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys040_reflection_balanced_complete_nsg00_unit_ideal

theorem reject_nsg00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c3 : y 3=0) (c4 : y 4=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_nsg00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 2,y 5,y 6,y 7,y 8,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_nsg00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · exact c3
    · exact c4
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_nsg00 x hz

#print axioms reject_nsg00

end
end MultiplicationBudget.BReflection.Balanced
