import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch14

/-! A constant contradiction and a guarded direction at the t pivot. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qdag10 : Mode := ⟨true,true,true,false⟩
def slot_qdag10 : Fin 11 → Fin (6+2) := ![1,0,1,2,1,3,4,1,5,6,7]

theorem consume_qdag10 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (face mode_qdag10 j) (chartVal x ∘ slot_qdag10)=0) : False := by
  have hd : digitCheck slot_qdag10 (face mode_qdag10 2)=true := by decide +kernel
  have hm : packedRow slot_qdag10 (face mode_qdag10 2)=[(0,19)] := by decide +kernel
  have b := packedRow_eval slot_qdag10 (face mode_qdag10 2) x (digitCheck_sound _ _ hd)
  rw [hm,hz 2] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact (by decide : ¬ 31 ∣ (19:ℕ)) ((CharP.cast_eq_zero_iff K 31 19).mp b)

theorem reject_qdag10 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=1) (c4 : y 4=1) (c7 : y 7=1)
    (hz : ∀ j,evalTerms (face mode_qdag10 j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 3,y 5,y 6,y 8,y 9,y 10] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qdag10 := by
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
    · rfl
  rw [he] at hz
  exact consume_qdag10 x hz

#print axioms reject_qdag10

def mode_qtab01_f : Mode := ⟨true,true,false,true⟩
def slot_qtab01_f : Fin 11 → Fin (6+2) := ![1,1,0,2,3,0,1,4,1,5,6]

theorem consume_qtab01_f {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 5*x 0=1)
    (hz : ∀ j,evalTerms (face mode_qtab01_f j) (chartVal x ∘ slot_qtab01_f)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=6) TransferCerts.sys075_reflection_balanced_complete_qtab01_f_orig x
  · intro raw hr
    simp only [TransferCerts.sys075_reflection_balanced_complete_qtab01_f_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qtab01_f (face mode_qtab01_f 0) x (unpackSPoly 6 0x8400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qtab01_f (face mode_qtab01_f 1) x (unpackSPoly 6 0x1004001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qtab01_f (face mode_qtab01_f 2) x (unpackSPoly 6 0x1080001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qtab01_f (face mode_qtab01_f 3) x (unpackSPoly 6 0x10800030000000001004003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qtab01_f (face mode_qtab01_f 5) x (unpackSPoly 6 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qtab01_f (face mode_qtab01_f 6) x (unpackSPoly 6 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qtab01_f (face mode_qtab01_f 7) x (unpackSPoly 6 0x40000001b000000002000001b0000000000084014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qtab01_f (face mode_qtab01_f 8) x (unpackSPoly 6 0x401d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qtab01_f (face mode_qtab01_f 9) x (unpackSPoly 6 0x8001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qtab01_f (face mode_qtab01_f 10) x (unpackSPoly 6 0x400004009000000002008000900000000000800190000000000004019)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys075_reflection_balanced_complete_qtab01_f_unit_ideal

theorem reject_qtab01_f {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1) (ne : y 3≠0)
    (hz : ∀ j,evalTerms (face mode_qtab01_f j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 3,y 4,y 7,y 9,y 10,(y 3)⁻¹] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtab01_f := by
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
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qtab01_f x (show (y 3)⁻¹*y 3=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qtab01_f

end
end MultiplicationBudget.BReflection.Balanced
