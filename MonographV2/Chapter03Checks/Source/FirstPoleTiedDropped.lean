import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch04

/-! At the first odd pivot with a small tenth slot, the fourth residual row retains its intercept. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_mb01 : Mode := ⟨false,false,false,true⟩
def withoutC (j : Fin 11) := (terms j).filter fun t => decide (t.e 8=0)
def mbRows (j : Fin 11) := if j=4 then withoutC j else face mode_mb01 j
def slot_mb01 : Fin 11 → Fin (8+2) := ![0,1,2,3,4,5,6,7,1,8,9]

theorem consume_mb01 {K : Type*} [Field K] [CharP K 31] (x : ℕ → K)
    (hz : ∀ j,evalTerms (mbRows j) (chartVal x ∘ slot_mb01)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=17) TransferCerts.sys021_reflection_balanced_complete_mb01_orig x
  · intro raw hr
    simp only [TransferCerts.sys021_reflection_balanced_complete_mb01_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_mb01 (mbRows 0) x (unpackSPoly 17 0x2000000b000000000108000b0000000000004016)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_mb01 (mbRows 1) x (unpackSPoly 17 0x10002000001e0000008000080001000000004008000c000000004000000b00000000200840050000000020004002000000000200001500000000000880020000000000008002)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_mb01 (mbRows 2) x (unpackSPoly 17 0x200002000001e00000080010000010000000060000017000000004100000c0000000040004016000000002100400500000000200080020000000001008002000000000010000c000000000008001c000000000000c0160000000000000016)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_mb01 (mbRows 3) x (unpackSPoly 17 0x1000200000050000008000080003000000800000000b000000004008000200000000400000070000000021080016000000002100000b00000000200840060000000020004015000000000200000100000000010840020000000001004016000000000008801c0000000000008008)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_mb01 (mbRows 4) x (unpackSPoly 17 0x21000000000020000000401080014000000040000400900000000030000080000000001088014000000000100801400000000001800090000000000100010000000000008c0030000000000080003000000000000c0110000000000000004)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_mb01 (mbRows 5) x (unpackSPoly 17 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_mb01 (mbRows 6) x (unpackSPoly 17 0x2000000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_mb01 (mbRows 7) x (unpackSPoly 17 0x10000000001b00000000010800140000000000004009)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_mb01 (mbRows 8) x (unpackSPoly 17 0x200000000001b000010000000401b000000040008001d000000000200000a000000000008801d000000000000801d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_mb01 (mbRows 9) x (unpackSPoly 17 0x200000000401b000000040100001d000000000100801d00000000001000130000000000080003000000000000c0090000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_mb01 (mbRows 10) x (unpackSPoly 17 0x2000000080009000200000000000a0000100001000009000010000000401400000004000800190000000400000009000000000200001e000000000108401d000000000100400900000000000880030000000000008017)
        (by decide +kernel) (by decide +kernel) (hz 10)
  · exact TransferCerts.sys021_reflection_balanced_complete_mb01_unit_ideal

theorem reject_mb01 {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c8 : y 8=1)
    (hz : ∀ j,evalTerms (mbRows j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 8 then (![y 2,y 3,y 4,y 5,y 6,y 7,y 9,y 10] : Fin 8 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_mb01 := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_mb01 x hz

#print axioms reject_mb01

end
end MultiplicationBudget.BReflection.Balanced
