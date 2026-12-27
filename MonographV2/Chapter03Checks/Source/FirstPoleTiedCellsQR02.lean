import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch05
import BReflection.TransferCerts.Batch11
import BReflection.TransferCerts.Batch13
import BReflection.TransferCerts.Batch10

/-! The specialized rows in region q imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qdsb00 : Mode := ⟨true,true,false,false⟩
def slot_qdsb00 : Fin 11 → Fin (6+2) := ![0,1,1,0,2,3,4,5,6,1,7]

theorem consume_qdsb00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdsb00 j) (chartVal x ∘ slot_qdsb00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=16) TransferCerts.sys071_reflection_balanced_complete_qdsb00_orig x
  · intro raw hr
    simp only [TransferCerts.sys071_reflection_balanced_complete_qdsb00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qdsb00 (face mode_qdsb00 1) x (unpackSPoly 16 0x8001e)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qdsb00 (face mode_qdsb00 2) x (unpackSPoly 16 0x800008001e00000000200040010000000000180017000000000010400c00000000001000160000000000084005000000000008000200000000000040020000000000000016)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qdsb00 (face mode_qdsb00 3) x (unpackSPoly 16 0x80005)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qdsb00 (face mode_qdsb00 4) x (unpackSPoly 16 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qdsb00 (face mode_qdsb00 5) x (unpackSPoly 16 0x4000000020000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qdsb00 (face mode_qdsb00 6) x (unpackSPoly 16 0x84000000020000008000000004000000000200401e000000000100401d00000000010000090000000000004017000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qdsb00 (face mode_qdsb00 7) x (unpackSPoly 16 0x800000001b000000040000001b000000000100401d000000000000401d0000000000000001)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qdsb00 (face mode_qdsb00 8) x (unpackSPoly 16 0x40000001b000000000200001c0000000001000019000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qdsb00 (face mode_qdsb00 9) x (unpackSPoly 16 0x840000001b000000800200001c0000008001000019000000800000001e000000040100401d000000040000401d0000000400000009000000000300001700000000020040190000000002000005000000000100401200000000010000190000000000004014000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qdsb00 (face mode_qdsb00 10) x (unpackSPoly 16 0x800100001b000000800000000600000004000040090000000400000014000000000200001600000000010040190000000001000009000000000000400f0000000000000003)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys071_reflection_balanced_complete_qdsb00_unit_ideal

theorem reject_qdsb00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=1) (c3 : y 3=0) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qdsb00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 4,y 5,y 6,y 7,y 8,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdsb00 := by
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
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qdsb00 x hz

#print axioms reject_qdsb00

def mode_qdsb10 : Mode := ⟨true,true,true,false⟩
def slot_qdsb10 : Fin 11 → Fin (5+2) := ![0,1,1,0,2,3,4,1,5,1,6]

theorem consume_qdsb10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdsb10 j) (chartVal x ∘ slot_qdsb10)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=16) TransferCerts.sys072_reflection_balanced_complete_qdsb10_orig x
  · intro raw hr
    simp only [TransferCerts.sys072_reflection_balanced_complete_qdsb10_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qdsb10 (face mode_qdsb10 2) x (unpackSPoly 16 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qdsb10 (face mode_qdsb10 4) x (unpackSPoly 16 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qdsb10 (face mode_qdsb10 5) x (unpackSPoly 16 0x200000020000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qdsb10 (face mode_qdsb10 6) x (unpackSPoly 16 0x4200000020000000400000004000000000200401e000000000100401d00000000010000090000000000004017000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qdsb10 (face mode_qdsb10 7) x (unpackSPoly 16 0x40000001b000000002000001b000000000100401d000000000000401d0000000000000001)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qdsb10 (face mode_qdsb10 8) x (unpackSPoly 16 0x2000001b000000000200001c0000000001000019000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qdsb10 (face mode_qdsb10 9) x (unpackSPoly 16 0x42000001b000000040200001c0000000401000019000000040000001e000000002100401d000000002000401d0000000020000009000000000300001700000000020040190000000002000005000000000100401200000000010000190000000000004014000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qdsb10 (face mode_qdsb10 10) x (unpackSPoly 16 0x40100001b000000040000000600000000200040090000000020000014000000000200001600000000010040190000000001000009000000000000400f0000000000000003)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys072_reflection_balanced_complete_qdsb10_unit_ideal

theorem reject_qdsb10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=1) (c3 : y 3=0) (c7 : y 7=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qdsb10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 4,y 5,y 6,y 8,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdsb10 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · rfl
    · rfl
    · exact c7
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qdsb10 x hz

#print axioms reject_qdsb10

def mode_qdsg00 : Mode := ⟨true,true,false,false⟩
def slot_qdsg00 : Fin 11 → Fin (5+2) := ![0,0,1,0,1,2,3,4,5,1,6]

theorem consume_qdsg00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdsg00 j) (chartVal x ∘ slot_qdsg00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=11) TransferCerts.sys073_reflection_balanced_complete_qdsg00_orig x
  · intro raw hr
    simp only [TransferCerts.sys073_reflection_balanced_complete_qdsg00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qdsg00 (face mode_qdsg00 1) x (unpackSPoly 11 0x401e)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qdsg00 (face mode_qdsg00 2) x (unpackSPoly 11 0x40000401e0000000001000001000000000000800c00000000000040050000000000000002)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qdsg00 (face mode_qdsg00 4) x (unpackSPoly 11 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qdsg00 (face mode_qdsg00 5) x (unpackSPoly 11 0x200000020000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qdsg00 (face mode_qdsg00 6) x (unpackSPoly 11 0x4200000020000000400000004000000000010001e000000000008001d0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qdsg00 (face mode_qdsg00 7) x (unpackSPoly 11 0x40000001b000000000008001d000000000000001d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qdsg00 (face mode_qdsg00 8) x (unpackSPoly 11 0x2000001b000000000010001c0000000000080019000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qdsg00 (face mode_qdsg00 9) x (unpackSPoly 11 0x42000001b000000040010001c0000000400080019000000040000001e000000002008001d000000002000001d000000000010001900000000000800120000000000000014)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qdsg00 (face mode_qdsg00 10) x (unpackSPoly 11 0x40008001b000000040000000600000000200000090000000000080019000000000000000f)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys073_reflection_balanced_complete_qdsg00_unit_ideal

theorem reject_qdsg00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=0) (c2 : y 2=1) (c3 : y 3=0) (c4 : y 4=1) (c9 : y 9=1)
    (hz : ∀ j,evalTerms (face mode_qdsg00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 5,y 6,y 7,y 8,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdsg00 := by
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
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qdsg00 x hz

#print axioms reject_qdsg00

def mode_qtab00 : Mode := ⟨true,true,false,false⟩
def slot_qtab00 : Fin 11 → Fin (6+2) := ![1,1,0,2,3,0,1,4,5,6,7]

theorem consume_qtab00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtab00 j) (chartVal x ∘ slot_qtab00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=10) TransferCerts.sys074_reflection_balanced_complete_qtab00_orig x
  · intro raw hr
    simp only [TransferCerts.sys074_reflection_balanced_complete_qtab00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qtab00 (face mode_qtab00 0) x (unpackSPoly 10 0x8400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qtab00 (face mode_qtab00 1) x (unpackSPoly 10 0x1004001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qtab00 (face mode_qtab00 2) x (unpackSPoly 10 0x1080001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qtab00 (face mode_qtab00 3) x (unpackSPoly 10 0x10800030000000001004003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qtab00 (face mode_qtab00 4) x (unpackSPoly 10 0x84000000020000000000084014)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qtab00 (face mode_qtab00 5) x (unpackSPoly 10 0x420000002000000000000401e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qtab00 (face mode_qtab00 6) x (unpackSPoly 10 0x8020000002000000000008001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qtab00 (face mode_qtab00 7) x (unpackSPoly 10 0x802000001b000000800000401d000000042000001b000000040008001d000000002008401400000000000800190000000000004019)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qtab00 (face mode_qtab00 8) x (unpackSPoly 10 0x40000001c000000002000401d0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qtab00 (face mode_qtab00 9) x (unpackSPoly 10 0x800000001c000000002008001d0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qtab00 (face mode_qtab00 10) x (unpackSPoly 10 0x840000001b0000008020004009000000800000001600000004200800090000000400000016000000002008001900000000200040190000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys074_reflection_balanced_complete_qtab00_unit_ideal

theorem reject_qtab00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=0) (c6 : y 6=1)
    (hz : ∀ j,evalTerms (face mode_qtab00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 3,y 4,y 7,y 8,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtab00 := by
    funext i
    fin_cases i
    · exact c0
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
  exact consume_qtab00 x hz

#print axioms reject_qtab00

def mode_qtag00 : Mode := ⟨true,true,false,false⟩
def slot_qtag00 : Fin 11 → Fin (5+2) := ![1,0,0,2,1,0,1,3,4,5,6]

theorem consume_qtag00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qtag00 j) (chartVal x ∘ slot_qtag00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=7) TransferCerts.sys084_reflection_balanced_complete_qtag00_orig x
  · intro raw hr
    simp only [TransferCerts.sys084_reflection_balanced_complete_qtag00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qtag00 (face mode_qtag00 0) x (unpackSPoly 7 0x400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qtag00 (face mode_qtag00 1) x (unpackSPoly 7 0x84001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qtag00 (face mode_qtag00 2) x (unpackSPoly 7 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qtag00 (face mode_qtag00 3) x (unpackSPoly 7 0x80003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qtag00 (face mode_qtag00 4) x (unpackSPoly 7 0x4200000020000000000004014)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qtag00 (face mode_qtag00 5) x (unpackSPoly 7 0x21000002000000000000401e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qtag00 (face mode_qtag00 6) x (unpackSPoly 7 0x401000002000000000000001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qtag00 (face mode_qtag00 7) x (unpackSPoly 7 0x40100001b000000040000401d000000002000001d00000000010040140000000000000019)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qtag00 (face mode_qtag00 8) x (unpackSPoly 7 0x2000001c000000000100401d0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qtag00 (face mode_qtag00 9) x (unpackSPoly 7 0x40000001c000000000100001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qtag00 (face mode_qtag00 10) x (unpackSPoly 7 0x42000001b0000000401004009000000040000001600000000210000090000000001000019)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys084_reflection_balanced_complete_qtag00_unit_ideal

theorem reject_qtag00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=0) (c6 : y 6=1)
    (hz : ∀ j,evalTerms (face mode_qtag00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 7,y 8,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtag00 := by
    funext i
    fin_cases i
    · exact c0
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
  exact consume_qtag00 x hz

#print axioms reject_qtag00

end
end MultiplicationBudget.BReflection.Balanced
