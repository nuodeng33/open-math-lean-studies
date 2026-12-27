import FirstPoleTiedLevelsS
import BReflection.TransferCerts.Batch07
import BReflection.TransferCerts.Batch01

/-! All normalized choices for the bxs leading rows over the residue field. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 60000000

open Ninth (chartVal)
variable {K : Type} [Field K] [CharP K 31]

def const_bxsa : Fin 11 → Option ℤ := ![some (1),none,none,some (14),some (11),some (1),none,some (0),none,some (5),none]
def slot_bxsa : Fin 11 → Fin (5+2) := ![0,2,3,0,0,0,4,0,5,0,6]

theorem reject_bxsa (y : Fin 11 → K)
    (e0 : y 0=1) (e3 : y 3=14) (e4 : y 4=11) (e5 : y 5=1) (e7 : y 7=0) (e9 : y 9=5)
    (h : ∀ j,evalTerms (bxsInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 5 then (![y 1,y 2,y 6,y 8,y 10] : Fin 5 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_bxsa (chartVal x ∘ slot_bxsa) := by
    funext i
    fin_cases i
    · change y 0=((1:ℤ):K)
      simpa using e0
    · rfl
    · rfl
    · change y 3=((14:ℤ):K)
      simpa using e3
    · change y 4=((11:ℤ):K)
      simpa using e4
    · change y 5=((1:ℤ):K)
      simpa using e5
    · rfl
    · change y 7=((0:ℤ):K)
      simpa using e7
    · rfl
    · change y 9=((5:ℤ):K)
      simpa using e9
    · rfl
  have hz := prepare h const_bxsa slot_bxsa x hv
  exact rejectNumber slot_bxsa ((bxsInitial 5).map (pin const_bxsa)) x (hz 5) 14
    (by decide +kernel) (by decide +kernel) (by decide)

#print axioms reject_bxsa

def const_bxsb : Fin 11 → Option ℤ := ![some (0),some (1),none,some (14),some (11),some (1),none,some (0),none,some (5),none]
def slot_bxsb : Fin 11 → Fin (4+2) := ![0,0,2,0,0,0,3,0,4,0,5]

theorem reject_bxsb (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=1) (e3 : y 3=14) (e4 : y 4=11) (e5 : y 5=1) (e7 : y 7=0) (e9 : y 9=5)
    (h : ∀ j,evalTerms (bxsInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 4 then (![y 2,y 6,y 8,y 10] : Fin 4 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_bxsb (chartVal x ∘ slot_bxsb) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((1:ℤ):K)
      simpa using e1
    · rfl
    · change y 3=((14:ℤ):K)
      simpa using e3
    · change y 4=((11:ℤ):K)
      simpa using e4
    · change y 5=((1:ℤ):K)
      simpa using e5
    · rfl
    · change y 7=((0:ℤ):K)
      simpa using e7
    · rfl
    · change y 9=((5:ℤ):K)
      simpa using e9
    · rfl
  have hz := prepare h const_bxsb slot_bxsb x hv
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=4) (uFuel:=12) TransferCerts.sys015_reflection_balanced_complete_bxsb_orig x _ TransferCerts.sys015_reflection_balanced_complete_bxsb_unit_ideal
  intro v hv
  simp only [TransferCerts.sys015_reflection_balanced_complete_bxsb_orig,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed_archive_zero slot_bxsb ((bxsInitial 0).map (pin const_bxsb)) x (unpackSPoly 12 0x2000000a000000000000000f)
      (by decide +kernel) (by decide +kernel) (hz 0)
  · exact packed_archive_zero slot_bxsb ((bxsInitial 1).map (pin const_bxsb)) x (unpackSPoly 12 0x40000001000000000100000a0000000000080001000000000000c0140000000000008001)
      (by decide +kernel) (by decide +kernel) (hz 1)
  · exact packed_archive_zero slot_bxsb ((bxsInitial 2).map (pin const_bxsb)) x (unpackSPoly 12 0x21000002000000002000c004000000000010001400000000000880090000000000010005)
      (by decide +kernel) (by decide +kernel) (hz 2)
  · exact packed_archive_zero slot_bxsb ((bxsInitial 3).map (pin const_bxsb)) x (unpackSPoly 12 0x20000001000000000008000e000000000000800e000000000000401b)
      (by decide +kernel) (by decide +kernel) (hz 3)
  · exact packed_archive_zero slot_bxsb ((bxsInitial 4).map (pin const_bxsb)) x (unpackSPoly 12 0x4000401d00000000200800090000000020008009000000000100400b0000000001000001000000000010001000000000000880010000000000084006000000000001001a000000000000c016)
      (by decide +kernel) (by decide +kernel) (hz 4)
  · exact packed_archive_zero slot_bxsb ((bxsInitial 6).map (pin const_bxsb)) x (unpackSPoly 12 0x40000003000000002008000b000000002000801e0000000020004003000000000100001e000000000008400b000000000000c013000000000000800b)
      (by decide +kernel) (by decide +kernel) (hz 6)

#print axioms reject_bxsb

def const_bxsd : Fin 11 → Option ℤ := ![some (0),some (0),some (1),some (14),some (11),some (1),none,some (0),none,some (5),none]
def slot_bxsd : Fin 11 → Fin (3+2) := ![0,0,0,0,0,0,2,0,3,0,4]

theorem reject_bxsd (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=0) (e2 : y 2=1) (e3 : y 3=14) (e4 : y 4=11) (e5 : y 5=1) (e7 : y 7=0) (e9 : y 9=5)
    (h : ∀ j,evalTerms (bxsInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 3 then (![y 6,y 8,y 10] : Fin 3 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_bxsd (chartVal x ∘ slot_bxsd) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((0:ℤ):K)
      simpa using e1
    · change y 2=((1:ℤ):K)
      simpa using e2
    · change y 3=((14:ℤ):K)
      simpa using e3
    · change y 4=((11:ℤ):K)
      simpa using e4
    · change y 5=((1:ℤ):K)
      simpa using e5
    · rfl
    · change y 7=((0:ℤ):K)
      simpa using e7
    · rfl
    · change y 9=((5:ℤ):K)
      simpa using e9
    · rfl
  have hz := prepare h const_bxsd slot_bxsd x hv
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=3) (uFuel:=7) TransferCerts.sys016_reflection_balanced_complete_bxsd_orig x _ TransferCerts.sys016_reflection_balanced_complete_bxsd_unit_ideal
  intro v hv
  simp only [TransferCerts.sys016_reflection_balanced_complete_bxsd_orig,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed_archive_zero slot_bxsd ((bxsInitial 0).map (pin const_bxsd)) x (unpackSPoly 7 0x100000a)
      (by decide +kernel) (by decide +kernel) (hz 0)
  · exact packed_archive_zero slot_bxsd ((bxsInitial 1).map (pin const_bxsd)) x (unpackSPoly 7 0x8000a0000000000000014)
      (by decide +kernel) (by decide +kernel) (hz 1)
  · exact packed_archive_zero slot_bxsd ((bxsInitial 2).map (pin const_bxsd)) x (unpackSPoly 7 0x10800020000000001000004000000000000801400000000000040090000000000000005)
      (by decide +kernel) (by decide +kernel) (hz 2)
  · exact packed_archive_zero slot_bxsd ((bxsInitial 3).map (pin const_bxsd)) x (unpackSPoly 7 0x400e000000000000000e)
      (by decide +kernel) (by decide +kernel) (hz 3)
  · exact packed_archive_zero slot_bxsd ((bxsInitial 4).map (pin const_bxsd)) x (unpackSPoly 7 0x8000b00000000000080100000000000004001000000000000001a)
      (by decide +kernel) (by decide +kernel) (hz 4)
  · exact packed_archive_zero slot_bxsd ((bxsInitial 6).map (pin const_bxsd)) x (unpackSPoly 7 0x100400b000000000100001e000000000008001e000000000000400b0000000000000013)
      (by decide +kernel) (by decide +kernel) (hz 6)

#print axioms reject_bxsd

def const_bxst : Fin 11 → Option ℤ := ![some (0),some (0),some (0),some (14),some (11),some (1),some (1),some (0),none,some (5),none]
def slot_bxst : Fin 11 → Fin (2+2) := ![0,0,0,0,0,0,0,0,2,0,3]

theorem reject_bxst (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=0) (e2 : y 2=0) (e3 : y 3=14) (e4 : y 4=11) (e5 : y 5=1) (e6 : y 6=1) (e7 : y 7=0) (e9 : y 9=5)
    (h : ∀ j,evalTerms (bxsInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 2 then (![y 8,y 10] : Fin 2 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_bxst (chartVal x ∘ slot_bxst) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((0:ℤ):K)
      simpa using e1
    · change y 2=((0:ℤ):K)
      simpa using e2
    · change y 3=((14:ℤ):K)
      simpa using e3
    · change y 4=((11:ℤ):K)
      simpa using e4
    · change y 5=((1:ℤ):K)
      simpa using e5
    · change y 6=((1:ℤ):K)
      simpa using e6
    · change y 7=((0:ℤ):K)
      simpa using e7
    · rfl
    · change y 9=((5:ℤ):K)
      simpa using e9
    · rfl
  have hz := prepare h const_bxst slot_bxst x hv
  exact rejectNumber slot_bxst ((bxsInitial 3).map (pin const_bxst)) x (hz 3) 18
    (by decide +kernel) (by decide +kernel) (by decide)

#print axioms reject_bxst

def const_bxsc : Fin 11 → Option ℤ := ![some (0),some (0),some (0),some (14),some (11),some (1),some (0),some (0),some (1),some (5),none]
def slot_bxsc : Fin 11 → Fin (1+2) := ![0,0,0,0,0,0,0,0,0,0,2]

theorem reject_bxsc (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=0) (e2 : y 2=0) (e3 : y 3=14) (e4 : y 4=11) (e5 : y 5=1) (e6 : y 6=0) (e7 : y 7=0) (e8 : y 8=1) (e9 : y 9=5)
    (h : ∀ j,evalTerms (bxsInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 1 then (![y 10] : Fin 1 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_bxsc (chartVal x ∘ slot_bxsc) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((0:ℤ):K)
      simpa using e1
    · change y 2=((0:ℤ):K)
      simpa using e2
    · change y 3=((14:ℤ):K)
      simpa using e3
    · change y 4=((11:ℤ):K)
      simpa using e4
    · change y 5=((1:ℤ):K)
      simpa using e5
    · change y 6=((0:ℤ):K)
      simpa using e6
    · change y 7=((0:ℤ):K)
      simpa using e7
    · change y 8=((1:ℤ):K)
      simpa using e8
    · change y 9=((5:ℤ):K)
      simpa using e9
    · rfl
  have hz := prepare h const_bxsc slot_bxsc x hv
  exact rejectNumber slot_bxsc ((bxsInitial 1).map (pin const_bxsc)) x (hz 1) 4
    (by decide +kernel) (by decide +kernel) (by decide)

#print axioms reject_bxsc

def const_bxsr : Fin 11 → Option ℤ := ![some (0),some (0),some (0),some (14),some (11),some (1),some (0),some (0),some (0),some (5),some (1)]
def slot_bxsr : Fin 11 → Fin (0+2) := ![0,0,0,0,0,0,0,0,0,0,0]

theorem reject_bxsr (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=0) (e2 : y 2=0) (e3 : y 3=14) (e4 : y 4=11) (e5 : y 5=1) (e6 : y 6=0) (e7 : y 7=0) (e8 : y 8=0) (e9 : y 9=5) (e10 : y 10=1)
    (h : ∀ j,evalTerms (bxsInitial j) y=0) : False := by
  let x : ℕ → K := fun _ => 0
  have hv : y=setAt const_bxsr (chartVal x ∘ slot_bxsr) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((0:ℤ):K)
      simpa using e1
    · change y 2=((0:ℤ):K)
      simpa using e2
    · change y 3=((14:ℤ):K)
      simpa using e3
    · change y 4=((11:ℤ):K)
      simpa using e4
    · change y 5=((1:ℤ):K)
      simpa using e5
    · change y 6=((0:ℤ):K)
      simpa using e6
    · change y 7=((0:ℤ):K)
      simpa using e7
    · change y 8=((0:ℤ):K)
      simpa using e8
    · change y 9=((5:ℤ):K)
      simpa using e9
    · change y 10=((1:ℤ):K)
      simpa using e10
  have hz := prepare h const_bxsr slot_bxsr x hv
  exact rejectNumber slot_bxsr ((bxsInitial 0).map (pin const_bxsr)) x (hz 0) 4
    (by decide +kernel) (by decide +kernel) (by decide)

#print axioms reject_bxsr
end
end MultiplicationBudget.BReflection.Balanced.Blowup
