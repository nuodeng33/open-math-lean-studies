import FirstPoleTiedLevelsT
import BReflection.TransferCerts.Batch04

/-! All normalized choices for the cubic leading rows over the residue field. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 60000000

open Ninth (chartVal)
variable {K : Type} [Field K] [CharP K 31]

def const_end3 : Fin 11 → Option ℤ := ![some (7),some (-7),none,some (4),some (1),some (1),none,some (0),none,none,none]
def slot_end3 : Fin 11 → Fin (5+2) := ![0,0,2,0,0,0,3,0,4,5,6]

theorem reject_end3 (y : Fin 11 → K)
    (e0 : y 0=7) (e1 : y 1= -7) (e3 : y 3=4) (e4 : y 4=1) (e5 : y 5=1) (e7 : y 7=0)
    (h : ∀ j,evalTerms (cubicInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 5 then (![y 2,y 6,y 8,y 9,y 10] : Fin 5 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_end3 (chartVal x ∘ slot_end3) := by
    funext i
    fin_cases i
    · change y 0=((7:ℤ):K)
      simpa using e0
    · change y 1=((-7:ℤ):K)
      simpa using e1
    · rfl
    · change y 3=((4:ℤ):K)
      simpa using e3
    · change y 4=((1:ℤ):K)
      simpa using e4
    · change y 5=((1:ℤ):K)
      simpa using e5
    · rfl
    · change y 7=((0:ℤ):K)
      simpa using e7
    · rfl
    · rfl
    · rfl
  have hz := prepare h const_end3 slot_end3 x hv
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=12) TransferCerts.sys017_reflection_balanced_complete_end3_orig x _ TransferCerts.sys017_reflection_balanced_complete_end3_unit_ideal
  intro v hv
  simp only [TransferCerts.sys017_reflection_balanced_complete_end3_orig,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed_archive_zero slot_end3 ((cubicInitial 0).map (pin const_end3)) x (unpackSPoly 12 0x4000000020000000000000006)
      (by decide +kernel) (by decide +kernel) (hz 0)
  · exact packed_archive_zero slot_end3 ((cubicInitial 1).map (pin const_end3)) x (unpackSPoly 12 0x80000001800000000010000020000000000080017000000000000c0040000000000008017)
      (by decide +kernel) (by decide +kernel) (hz 1)
  · exact packed_archive_zero slot_end3 ((cubicInitial 2).map (pin const_end3)) x (unpackSPoly 12 0x401000002000000040000c004000000002000001c000000000010001e000000000008801d0000000000010017)
      (by decide +kernel) (by decide +kernel) (hz 2)
  · exact packed_archive_zero slot_end3 ((cubicInitial 3).map (pin const_end3)) x (unpackSPoly 12 0x40000401b0000000400000017000000000008001d000000000000801d0000000000004005)
      (by decide +kernel) (by decide +kernel) (hz 3)
  · exact packed_archive_zero slot_end3 ((cubicInitial 4).map (pin const_end3)) x (unpackSPoly 12 0x80000400e000000040008000e000000040000800e000000000100401b0000000001000017000000000010001c0000000000088019000000000008400e000000000001001e000000000000c00a)
      (by decide +kernel) (by decide +kernel) (hz 4)
  · exact packed_archive_zero slot_end3 ((cubicInitial 5).map (pin const_end3)) x (unpackSPoly 12 0x2000001e)
      (by decide +kernel) (by decide +kernel) (hz 5)
  · exact packed_archive_zero slot_end3 ((cubicInitial 6).map (pin const_end3)) x (unpackSPoly 12 0x80000000f000000040008001b0000000400008006000000040000400700000000010000090000000000084019000000000000c00f0000000000008017)
      (by decide +kernel) (by decide +kernel) (hz 6)

#print axioms reject_end3
end
end MultiplicationBudget.BReflection.Balanced.Blowup
