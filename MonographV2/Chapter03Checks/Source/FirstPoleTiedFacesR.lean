import FirstPoleTiedLevelsR
import BReflection.TransferCerts.Batch03
import BReflection.TransferCerts.Batch10
import BReflection.TransferCerts.Batch08

/-! All normalized choices for the bxr leading rows over the residue field. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 60000000

open Ninth (chartVal)
variable {K : Type} [Field K] [CharP K 31]

def const_bxra : Fin 11 → Option ℤ := ![some (1),none,none,some (11),some (14),some (1),none,some (0),none,none,some (5)]
def slot_bxra : Fin 11 → Fin (5+2) := ![0,2,3,0,0,0,4,0,5,6,0]

theorem reject_bxra (y : Fin 11 → K)
    (e0 : y 0=1) (e3 : y 3=11) (e4 : y 4=14) (e5 : y 5=1) (e7 : y 7=0) (e10 : y 10=5)
    (h : ∀ j,evalTerms (bxrInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 5 then (![y 1,y 2,y 6,y 8,y 9] : Fin 5 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_bxra (chartVal x ∘ slot_bxra) := by
    funext i
    fin_cases i
    · change y 0=((1:ℤ):K)
      simpa using e0
    · rfl
    · rfl
    · change y 3=((11:ℤ):K)
      simpa using e3
    · change y 4=((14:ℤ):K)
      simpa using e4
    · change y 5=((1:ℤ):K)
      simpa using e5
    · rfl
    · change y 7=((0:ℤ):K)
      simpa using e7
    · rfl
    · rfl
    · change y 10=((5:ℤ):K)
      simpa using e10
  have hz := prepare h const_bxra slot_bxra x hv
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=10) TransferCerts.sys012_reflection_balanced_complete_bxra_orig x _ TransferCerts.sys012_reflection_balanced_complete_bxra_unit_ideal
  intro v hv
  simp only [TransferCerts.sys012_reflection_balanced_complete_bxra_orig,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed_archive_zero slot_bxra ((bxrInitial 0).map (pin const_bxra)) x (unpackSPoly 10 0x40000000a000000000100000b000000000010000b)
      (by decide +kernel) (by decide +kernel) (hz 0)
  · exact packed_archive_zero slot_bxra ((bxrInitial 1).map (pin const_bxra)) x (unpackSPoly 10 0x200001400000000011000090000000000200005000000000008000d0000000000004019)
      (by decide +kernel) (by decide +kernel) (hz 1)
  · exact packed_archive_zero slot_bxra ((bxrInitial 2).map (pin const_bxra)) x (unpackSPoly 10 0x2000000a00000000001800140000000000000005)
      (by decide +kernel) (by decide +kernel) (hz 2)
  · exact packed_archive_zero slot_bxra ((bxrInitial 3).map (pin const_bxra)) x (unpackSPoly 10 0x100000e000000000010000e)
      (by decide +kernel) (by decide +kernel) (hz 3)
  · exact packed_archive_zero slot_bxra ((bxrInitial 4).map (pin const_bxra)) x (unpackSPoly 10 0x210000090000000020100009000000000208001b000000000118000c00000000010000020000000000280003000000000010001c000000000008400c)
      (by decide +kernel) (by decide +kernel) (hz 4)
  · exact packed_archive_zero slot_bxra ((bxrInitial 5).map (pin const_bxra)) x (unpackSPoly 10 0x2008000b00000000020000100000000001100001000000000020001a000000000008000f)
      (by decide +kernel) (by decide +kernel) (hz 5)
  · exact packed_archive_zero slot_bxra ((bxrInitial 6).map (pin const_bxra)) x (unpackSPoly 10 0x2000001e000000000108000b00000000001800130000000000000012)
      (by decide +kernel) (by decide +kernel) (hz 6)

#print axioms reject_bxra

def const_bxrb : Fin 11 → Option ℤ := ![some (0),some (1),none,some (11),some (14),some (1),none,some (0),none,none,some (5)]
def slot_bxrb : Fin 11 → Fin (4+2) := ![0,0,2,0,0,0,3,0,4,5,0]

theorem reject_bxrb (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=1) (e3 : y 3=11) (e4 : y 4=14) (e5 : y 5=1) (e7 : y 7=0) (e10 : y 10=5)
    (h : ∀ j,evalTerms (bxrInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 4 then (![y 2,y 6,y 8,y 9] : Fin 4 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_bxrb (chartVal x ∘ slot_bxrb) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((1:ℤ):K)
      simpa using e1
    · rfl
    · change y 3=((11:ℤ):K)
      simpa using e3
    · change y 4=((14:ℤ):K)
      simpa using e4
    · change y 5=((1:ℤ):K)
      simpa using e5
    · rfl
    · change y 7=((0:ℤ):K)
      simpa using e7
    · rfl
    · rfl
    · change y 10=((5:ℤ):K)
      simpa using e10
  have hz := prepare h const_bxrb slot_bxrb x hv
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=4) (uFuel:=8) TransferCerts.sys013_reflection_balanced_complete_bxrb_orig x _ TransferCerts.sys013_reflection_balanced_complete_bxrb_unit_ideal
  intro v hv
  simp only [TransferCerts.sys013_reflection_balanced_complete_bxrb_orig,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed_archive_zero slot_bxrb ((bxrInitial 0).map (pin const_bxrb)) x (unpackSPoly 8 0x2000000a000000000008000b000000000000800b)
      (by decide +kernel) (by decide +kernel) (hz 0)
  · exact packed_archive_zero slot_bxrb ((bxrInitial 1).map (pin const_bxrb)) x (unpackSPoly 8 0x100014000000000008800900000000000100050000000000000019)
      (by decide +kernel) (by decide +kernel) (hz 1)
  · exact packed_archive_zero slot_bxrb ((bxrInitial 2).map (pin const_bxrb)) x (unpackSPoly 8 0x100000a000000000000c014)
      (by decide +kernel) (by decide +kernel) (hz 2)
  · exact packed_archive_zero slot_bxrb ((bxrInitial 3).map (pin const_bxrb)) x (unpackSPoly 8 0x8000e000000000000800e)
      (by decide +kernel) (by decide +kernel) (hz 3)
  · exact packed_archive_zero slot_bxrb ((bxrInitial 4).map (pin const_bxrb)) x (unpackSPoly 8 0x10800090000000001008009000000000010401b000000000008c00c0000000000014003000000000000400c)
      (by decide +kernel) (by decide +kernel) (hz 4)
  · exact packed_archive_zero slot_bxrb ((bxrInitial 5).map (pin const_bxrb)) x (unpackSPoly 8 0x100400b00000000001000100000000000088001000000000001001a)
      (by decide +kernel) (by decide +kernel) (hz 5)
  · exact packed_archive_zero slot_bxrb ((bxrInitial 6).map (pin const_bxrb)) x (unpackSPoly 8 0x100001e000000000008400b000000000000c013)
      (by decide +kernel) (by decide +kernel) (hz 6)

#print axioms reject_bxrb

def const_bxrd : Fin 11 → Option ℤ := ![some (0),some (0),some (1),some (11),some (14),some (1),none,some (0),none,none,some (5)]
def slot_bxrd : Fin 11 → Fin (3+2) := ![0,0,0,0,0,0,2,0,3,4,0]

theorem reject_bxrd (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=0) (e2 : y 2=1) (e3 : y 3=11) (e4 : y 4=14) (e5 : y 5=1) (e7 : y 7=0) (e10 : y 10=5)
    (h : ∀ j,evalTerms (bxrInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 3 then (![y 6,y 8,y 9] : Fin 3 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_bxrd (chartVal x ∘ slot_bxrd) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((0:ℤ):K)
      simpa using e1
    · change y 2=((1:ℤ):K)
      simpa using e2
    · change y 3=((11:ℤ):K)
      simpa using e3
    · change y 4=((14:ℤ):K)
      simpa using e4
    · change y 5=((1:ℤ):K)
      simpa using e5
    · rfl
    · change y 7=((0:ℤ):K)
      simpa using e7
    · rfl
    · rfl
    · change y 10=((5:ℤ):K)
      simpa using e10
  have hz := prepare h const_bxrd slot_bxrd x hv
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=3) (uFuel:=7) TransferCerts.sys014_reflection_balanced_complete_bxrd_orig x _ TransferCerts.sys014_reflection_balanced_complete_bxrd_unit_ideal
  intro v hv
  simp only [TransferCerts.sys014_reflection_balanced_complete_bxrd_orig,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed_archive_zero slot_bxrd ((bxrInitial 0).map (pin const_bxrd)) x (unpackSPoly 7 0x100000a000000000000400b000000000000000b)
      (by decide +kernel) (by decide +kernel) (hz 0)
  · exact packed_archive_zero slot_bxrd ((bxrInitial 1).map (pin const_bxrd)) x (unpackSPoly 7 0x801400000000000040090000000000000005)
      (by decide +kernel) (by decide +kernel) (hz 1)
  · exact packed_archive_zero slot_bxrd ((bxrInitial 2).map (pin const_bxrd)) x (unpackSPoly 7 0x8000a0000000000000014)
      (by decide +kernel) (by decide +kernel) (hz 2)
  · exact packed_archive_zero slot_bxrd ((bxrInitial 3).map (pin const_bxrd)) x (unpackSPoly 7 0x400e000000000000000e)
      (by decide +kernel) (by decide +kernel) (hz 3)
  · exact packed_archive_zero slot_bxrd ((bxrInitial 4).map (pin const_bxrd)) x (unpackSPoly 7 0x840090000000000080009000000000000801b000000000000400c0000000000000003)
      (by decide +kernel) (by decide +kernel) (hz 4)
  · exact packed_archive_zero slot_bxrd ((bxrInitial 5).map (pin const_bxrd)) x (unpackSPoly 7 0x8000b00000000000080100000000000004001000000000000001a)
      (by decide +kernel) (by decide +kernel) (hz 5)
  · exact packed_archive_zero slot_bxrd ((bxrInitial 6).map (pin const_bxrd)) x (unpackSPoly 7 0x8001e000000000000400b0000000000000013)
      (by decide +kernel) (by decide +kernel) (hz 6)

#print axioms reject_bxrd

def const_bxrt : Fin 11 → Option ℤ := ![some (0),some (0),some (0),some (11),some (14),some (1),some (1),some (0),none,none,some (5)]
def slot_bxrt : Fin 11 → Fin (2+2) := ![0,0,0,0,0,0,0,0,2,3,0]

theorem reject_bxrt (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=0) (e2 : y 2=0) (e3 : y 3=11) (e4 : y 4=14) (e5 : y 5=1) (e6 : y 6=1) (e7 : y 7=0) (e10 : y 10=5)
    (h : ∀ j,evalTerms (bxrInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 2 then (![y 8,y 9] : Fin 2 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_bxrt (chartVal x ∘ slot_bxrt) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((0:ℤ):K)
      simpa using e1
    · change y 2=((0:ℤ):K)
      simpa using e2
    · change y 3=((11:ℤ):K)
      simpa using e3
    · change y 4=((14:ℤ):K)
      simpa using e4
    · change y 5=((1:ℤ):K)
      simpa using e5
    · change y 6=((1:ℤ):K)
      simpa using e6
    · change y 7=((0:ℤ):K)
      simpa using e7
    · rfl
    · rfl
    · change y 10=((5:ℤ):K)
      simpa using e10
  have hz := prepare h const_bxrt slot_bxrt x hv
  exact rejectNumber slot_bxrt ((bxrInitial 1).map (pin const_bxrt)) x (hz 1) 8
    (by decide +kernel) (by decide +kernel) (by decide)

#print axioms reject_bxrt

def const_bxrc : Fin 11 → Option ℤ := ![some (0),some (0),some (0),some (11),some (14),some (1),some (0),some (0),some (1),none,some (5)]
def slot_bxrc : Fin 11 → Fin (1+2) := ![0,0,0,0,0,0,0,0,0,2,0]

theorem reject_bxrc (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=0) (e2 : y 2=0) (e3 : y 3=11) (e4 : y 4=14) (e5 : y 5=1) (e6 : y 6=0) (e7 : y 7=0) (e8 : y 8=1) (e10 : y 10=5)
    (h : ∀ j,evalTerms (bxrInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 1 then (![y 9] : Fin 1 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_bxrc (chartVal x ∘ slot_bxrc) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((0:ℤ):K)
      simpa using e1
    · change y 2=((0:ℤ):K)
      simpa using e2
    · change y 3=((11:ℤ):K)
      simpa using e3
    · change y 4=((14:ℤ):K)
      simpa using e4
    · change y 5=((1:ℤ):K)
      simpa using e5
    · change y 6=((0:ℤ):K)
      simpa using e6
    · change y 7=((0:ℤ):K)
      simpa using e7
    · change y 8=((1:ℤ):K)
      simpa using e8
    · rfl
    · change y 10=((5:ℤ):K)
      simpa using e10
  have hz := prepare h const_bxrc slot_bxrc x hv
  exact rejectNumber slot_bxrc ((bxrInitial 2).map (pin const_bxrc)) x (hz 2) 4
    (by decide +kernel) (by decide +kernel) (by decide)

#print axioms reject_bxrc

def const_bxrs : Fin 11 → Option ℤ := ![some (0),some (0),some (0),some (11),some (14),some (1),some (0),some (0),some (0),some (1),some (5)]
def slot_bxrs : Fin 11 → Fin (0+2) := ![0,0,0,0,0,0,0,0,0,0,0]

theorem reject_bxrs (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=0) (e2 : y 2=0) (e3 : y 3=11) (e4 : y 4=14) (e5 : y 5=1) (e6 : y 6=0) (e7 : y 7=0) (e8 : y 8=0) (e9 : y 9=1) (e10 : y 10=5)
    (h : ∀ j,evalTerms (bxrInitial j) y=0) : False := by
  let x : ℕ → K := fun _ => 0
  have hv : y=setAt const_bxrs (chartVal x ∘ slot_bxrs) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((0:ℤ):K)
      simpa using e1
    · change y 2=((0:ℤ):K)
      simpa using e2
    · change y 3=((11:ℤ):K)
      simpa using e3
    · change y 4=((14:ℤ):K)
      simpa using e4
    · change y 5=((1:ℤ):K)
      simpa using e5
    · change y 6=((0:ℤ):K)
      simpa using e6
    · change y 7=((0:ℤ):K)
      simpa using e7
    · change y 8=((0:ℤ):K)
      simpa using e8
    · change y 9=((1:ℤ):K)
      simpa using e9
    · change y 10=((5:ℤ):K)
      simpa using e10
  have hz := prepare h const_bxrs slot_bxrs x hv
  exact rejectNumber slot_bxrs ((bxrInitial 0).map (pin const_bxrs)) x (hz 0) 4
    (by decide +kernel) (by decide +kernel) (by decide)

#print axioms reject_bxrs
end
end MultiplicationBudget.BReflection.Balanced.Blowup
