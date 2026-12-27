import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch04
import BReflection.TransferCerts.Batch13
import BReflection.TransferCerts.Batch08
import BReflection.TransferCerts.Batch14
import BReflection.TransferCerts.Batch09

/-! The specialized rows in region q imply the exact certified equations over every residue extension of characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qxab10 : Mode := ⟨true,true,true,false⟩
def slot_qxab10 : Fin 11 → Fin (6+2) := ![1,1,0,2,3,1,4,1,5,6,7]

theorem consume_qxab10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxab10 j) (chartVal x ∘ slot_qxab10)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=11) TransferCerts.sys088_reflection_balanced_complete_qxab10_orig x
  · intro raw hr
    simp only [TransferCerts.sys088_reflection_balanced_complete_qxab10_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxab10 (face mode_qxab10 0) x (unpackSPoly 11 0x8400b000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qxab10 (face mode_qxab10 1) x (unpackSPoly 11 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qxab10 (face mode_qxab10 2) x (unpackSPoly 11 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qxab10 (face mode_qxab10 3) x (unpackSPoly 11 0x8000300000000000040030000000000000002)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qxab10 (face mode_qxab10 4) x (unpackSPoly 11 0x840000000200000000200000160000000001084014)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qxab10 (face mode_qxab10 5) x (unpackSPoly 11 0x420000002000000000200401e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxab10 (face mode_qxab10 6) x (unpackSPoly 11 0x8020000002000000000208001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxab10 (face mode_qxab10 7) x (unpackSPoly 11 0x802000001b000000800100401d000000042000001b000000040108001d000000002008401400000000020800190000000002004019000000000200001d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxab10 (face mode_qxab10 8) x (unpackSPoly 11 0x40200001c000000002100401d0000000003000017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxab10 (face mode_qxab10 9) x (unpackSPoly 11 0x800200001c000000002108001d0000000003000017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxab10 (face mode_qxab10 10) x (unpackSPoly 11 0x840100001b00000080200040090000008002000016000000042008000900000004020000160000000021080019000000002100401900000000210000120000000003000017)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys088_reflection_balanced_complete_qxab10_unit_ideal

theorem reject_qxab10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_qxab10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 3,y 4,y 6,y 8,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxab10 := by
    funext i
    fin_cases i
    · exact c0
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
  exact consume_qxab10 x hz

#print axioms reject_qxab10

def mode_qxag00 : Mode := ⟨true,true,false,false⟩
def slot_qxag00 : Fin 11 → Fin (6+2) := ![1,0,0,2,1,1,3,4,5,6,7]

theorem consume_qxag00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxag00 j) (chartVal x ∘ slot_qxag00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=7) TransferCerts.sys089_reflection_balanced_complete_qxag00_orig x
  · intro raw hr
    simp only [TransferCerts.sys089_reflection_balanced_complete_qxag00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxag00 (face mode_qxag00 0) x (unpackSPoly 7 0x400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qxag00 (face mode_qxag00 1) x (unpackSPoly 7 0x40000001e0000000001004001000000000000400c0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qxag00 (face mode_qxag00 2) x (unpackSPoly 7 0x800000001e0000000001000001000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qxag00 (face mode_qxag00 3) x (unpackSPoly 7 0x8000000005000000000100000300000000000040160000000000000002)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qxag00 (face mode_qxag00 4) x (unpackSPoly 7 0x84000000020000000000084014)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qxag00 (face mode_qxag00 5) x (unpackSPoly 7 0x420000002000000000010401e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxag00 (face mode_qxag00 6) x (unpackSPoly 7 0x8020000002000000000010001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxag00 (face mode_qxag00 7) x (unpackSPoly 7 0x802000001b000000800008401d000000040008001d00000000200040140000000000100019)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxag00 (face mode_qxag00 8) x (unpackSPoly 7 0x40010001c000000002008401d0000000000180017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxag00 (face mode_qxag00 9) x (unpackSPoly 7 0x800010001c000000002008001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxag00 (face mode_qxag00 10) x (unpackSPoly 7 0x840008001b0000008020004009000000800010001600000004200000090000000020080019)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys089_reflection_balanced_complete_qxag00_unit_ideal

theorem reject_qxag00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=1)
    (hz : ∀ j,evalTerms (face mode_qxag00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 3,y 6,y 7,y 8,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxag00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxag00 x hz

#print axioms reject_qxag00

def mode_qxag01 : Mode := ⟨true,true,false,true⟩
def slot_qxag01 : Fin 11 → Fin (5+2) := ![1,0,0,2,1,1,3,4,1,5,6]

theorem consume_qxag01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxag01 j) (chartVal x ∘ slot_qxag01)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=6) TransferCerts.sys090_reflection_balanced_complete_qxag01_orig x
  · intro raw hr
    simp only [TransferCerts.sys090_reflection_balanced_complete_qxag01_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxag01 (face mode_qxag01 0) x (unpackSPoly 6 0x400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qxag01 (face mode_qxag01 1) x (unpackSPoly 6 0x2000001e0000000001004001000000000000400c0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qxag01 (face mode_qxag01 2) x (unpackSPoly 6 0x40000001e0000000001000001000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qxag01 (face mode_qxag01 3) x (unpackSPoly 6 0x400000005000000000100000300000000000040160000000000000002)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qxag01 (face mode_qxag01 5) x (unpackSPoly 6 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxag01 (face mode_qxag01 6) x (unpackSPoly 6 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxag01 (face mode_qxag01 7) x (unpackSPoly 6 0x40000001b0000000000004014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxag01 (face mode_qxag01 8) x (unpackSPoly 6 0x8401d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxag01 (face mode_qxag01 9) x (unpackSPoly 6 0x8001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxag01 (face mode_qxag01 10) x (unpackSPoly 6 0x40000400900000000200000090000000000080019)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys090_reflection_balanced_complete_qxag01_unit_ideal

theorem reject_qxag01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=1) (c5 : y 5=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qxag01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 6,y 7,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxag01 := by
    funext i
    fin_cases i
    · exact c0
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
  exact consume_qxag01 x hz

#print axioms reject_qxag01

def mode_qxfb00 : Mode := ⟨true,true,false,false⟩
def slot_qxfb00 : Fin 11 → Fin (6+2) := ![0,1,0,1,2,1,3,4,5,6,7]

theorem consume_qxfb00 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxfb00 j) (chartVal x ∘ slot_qxfb00)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=7) TransferCerts.sys095_reflection_balanced_complete_qxfb00_orig x
  · intro raw hr
    simp only [TransferCerts.sys095_reflection_balanced_complete_qxfb00_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxfb00 (face mode_qxfb00 0) x (unpackSPoly 7 0x400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qxfb00 (face mode_qxfb00 1) x (unpackSPoly 7 0x40000001e0000000001000001000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qxfb00 (face mode_qxfb00 2) x (unpackSPoly 7 0x800000001e0000000001004001000000000000400c0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qxfb00 (face mode_qxfb00 3) x (unpackSPoly 7 0x400000005000000000100000300000000000040160000000000000002)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qxfb00 (face mode_qxfb00 4) x (unpackSPoly 7 0x84000000020000000000084014)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qxfb00 (face mode_qxfb00 5) x (unpackSPoly 7 0x420000002000000000010001e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxfb00 (face mode_qxfb00 6) x (unpackSPoly 7 0x8020000002000000000010401e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxfb00 (face mode_qxfb00 7) x (unpackSPoly 7 0x800008001d000000042000001b000000040008401d00000000200040140000000000100019)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxfb00 (face mode_qxfb00 8) x (unpackSPoly 7 0x40010001c000000002008001d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxfb00 (face mode_qxfb00 9) x (unpackSPoly 7 0x800010001c000000002008401d0000000000180017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxfb00 (face mode_qxfb00 10) x (unpackSPoly 7 0x840008001b0000008020000009000000042000400900000004001000160000000020080019)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys095_reflection_balanced_complete_qxfb00_unit_ideal

theorem reject_qxfb00 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=1) (c5 : y 5=1)
    (hz : ∀ j,evalTerms (face mode_qxfb00 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 4,y 6,y 7,y 8,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxfb00 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · exact c5
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxfb00 x hz

#print axioms reject_qxfb00

def mode_qxfb01 : Mode := ⟨true,true,false,true⟩
def slot_qxfb01 : Fin 11 → Fin (5+2) := ![0,1,0,1,2,1,3,4,1,5,6]

theorem consume_qxfb01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qxfb01 j) (chartVal x ∘ slot_qxfb01)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=6) TransferCerts.sys096_reflection_balanced_complete_qxfb01_orig x
  · intro raw hr
    simp only [TransferCerts.sys096_reflection_balanced_complete_qxfb01_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxfb01 (face mode_qxfb01 0) x (unpackSPoly 6 0x400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qxfb01 (face mode_qxfb01 1) x (unpackSPoly 6 0x2000001e0000000001000001000000000000000c)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qxfb01 (face mode_qxfb01 2) x (unpackSPoly 6 0x40000001e0000000001004001000000000000400c0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qxfb01 (face mode_qxfb01 3) x (unpackSPoly 6 0x20000005000000000100000300000000000040160000000000000002)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qxfb01 (face mode_qxfb01 5) x (unpackSPoly 6 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxfb01 (face mode_qxfb01 6) x (unpackSPoly 6 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxfb01 (face mode_qxfb01 7) x (unpackSPoly 6 0x2000001b0000000000004014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxfb01 (face mode_qxfb01 8) x (unpackSPoly 6 0x8001d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxfb01 (face mode_qxfb01 9) x (unpackSPoly 6 0x8401d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxfb01 (face mode_qxfb01 10) x (unpackSPoly 6 0x40000000900000000200040090000000000080019)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys096_reflection_balanced_complete_qxfb01_unit_ideal

theorem reject_qxfb01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=1) (c5 : y 5=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (face mode_qxfb01 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 4,y 6,y 7,y 9,y 10] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxfb01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · exact c5
    · rfl
    · rfl
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxfb01 x hz

#print axioms reject_qxfb01

end
end MultiplicationBudget.BReflection.Balanced
