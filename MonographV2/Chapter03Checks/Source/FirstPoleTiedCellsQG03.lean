import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch10
import BReflection.TransferCerts.Batch05

/-! The inverse constraints give necessary zero coordinates in the exceptional corners. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qxsb10_r : Mode := ⟨true,true,true,false⟩
def slot_qxsb10_r : Fin 11 → Fin (5+2) := ![0,1,0,0,2,1,3,1,4,1,5]

theorem consume_qxsb10_r {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 4*x 3=1)
    (hz : ∀ j,evalTerms (face mode_qxsb10_r j) (chartVal x ∘ slot_qxsb10_r)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=5) TransferCerts.sys099_reflection_balanced_complete_qxsb10_r_orig x
  · intro raw hr
    simp only [TransferCerts.sys099_reflection_balanced_complete_qxsb10_r_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxsb10_r (face mode_qxsb10_r 2) x (unpackSPoly 5 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qxsb10_r (face mode_qxsb10_r 4) x (unpackSPoly 5 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qxsb10_r (face mode_qxsb10_r 5) x (unpackSPoly 5 0x1000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxsb10_r (face mode_qxsb10_r 6) x (unpackSPoly 5 0x21000002000000000010401e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxsb10_r (face mode_qxsb10_r 7) x (unpackSPoly 5 0x100001b000000000008401d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxsb10_r (face mode_qxsb10_r 8) x (unpackSPoly 5 0x10001c)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxsb10_r (face mode_qxsb10_r 9) x (unpackSPoly 5 0x2010001c000000000108401d0000000000180017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxsb10_r (face mode_qxsb10_r 10) x (unpackSPoly 5 0x2008001b00000000010040090000000000100016)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys099_reflection_balanced_complete_qxsb10_r_unit_ideal

theorem reject_qxsb10_r {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=0) (c5 : y 5=1) (c7 : y 7=1) (c9 : y 9=1) (ne : y 10≠0)
    (hz : ∀ j,evalTerms (face mode_qxsb10_r j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 4,y 6,y 8,y 10,(y 10)⁻¹] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsb10_r := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · exact c5
    · rfl
    · exact c7
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qxsb10_r x (show (y 10)⁻¹*y 10=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qxsb10_r

def mode_qxsb10_t : Mode := ⟨true,true,true,false⟩
def slot_qxsb10_t : Fin 11 → Fin (5+2) := ![0,1,0,0,2,1,3,1,4,1,5]

theorem consume_qxsb10_t {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 4*x 1=1)
    (hz : ∀ j,evalTerms (face mode_qxsb10_t j) (chartVal x ∘ slot_qxsb10_t)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=5) TransferCerts.sys100_reflection_balanced_complete_qxsb10_t_orig x
  · intro raw hr
    simp only [TransferCerts.sys100_reflection_balanced_complete_qxsb10_t_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxsb10_t (face mode_qxsb10_t 2) x (unpackSPoly 5 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qxsb10_t (face mode_qxsb10_t 4) x (unpackSPoly 5 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qxsb10_t (face mode_qxsb10_t 5) x (unpackSPoly 5 0x1000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxsb10_t (face mode_qxsb10_t 6) x (unpackSPoly 5 0x21000002000000000010401e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxsb10_t (face mode_qxsb10_t 7) x (unpackSPoly 5 0x100001b000000000008401d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxsb10_t (face mode_qxsb10_t 8) x (unpackSPoly 5 0x10001c)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxsb10_t (face mode_qxsb10_t 9) x (unpackSPoly 5 0x2010001c000000000108401d0000000000180017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxsb10_t (face mode_qxsb10_t 10) x (unpackSPoly 5 0x2008001b00000000010040090000000000100016)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys100_reflection_balanced_complete_qxsb10_t_unit_ideal

theorem reject_qxsb10_t {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=0) (c5 : y 5=1) (c7 : y 7=1) (c9 : y 9=1) (ne : y 6≠0)
    (hz : ∀ j,evalTerms (face mode_qxsb10_t j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 4,y 6,y 8,y 10,(y 6)⁻¹] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsb10_t := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · rfl
    · exact c5
    · rfl
    · exact c7
    · rfl
    · exact c9
    · rfl
  rw [he] at hz
  exact consume_qxsb10_t x (show (y 6)⁻¹*y 6=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qxsb10_t

end
end MultiplicationBudget.BReflection.Balanced
