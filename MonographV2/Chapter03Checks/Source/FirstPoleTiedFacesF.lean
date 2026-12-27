import FirstPoleTiedLevelsF
import BReflection.TransferCerts.Batch10

/-! All normalized choices for the es leading rows over the residue field. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 60000000

open Ninth (chartVal)
variable {K : Type} [Field K] [CharP K 31]

def const_esd : Fin 11 → Option ℤ := ![some (0),some (0),some (1),some (0),none,some (1),none,some (0),none,none,none]
def slot_esd : Fin 11 → Fin (5+2) := ![0,0,0,0,2,0,3,0,4,5,6]

theorem reject_esd (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=0) (e2 : y 2=1) (e3 : y 3=0) (e5 : y 5=1) (e7 : y 7=0)
    (h : ∀ j,evalTerms (esInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 5 then (![y 4,y 6,y 8,y 9,y 10] : Fin 5 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_esd (chartVal x ∘ slot_esd) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((0:ℤ):K)
      simpa using e1
    · change y 2=((1:ℤ):K)
      simpa using e2
    · change y 3=((0:ℤ):K)
      simpa using e3
    · rfl
    · change y 5=((1:ℤ):K)
      simpa using e5
    · rfl
    · change y 7=((0:ℤ):K)
      simpa using e7
    · rfl
    · rfl
    · rfl
  have hz := prepare h const_esd slot_esd x hv
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=18) TransferCerts.sys018_reflection_balanced_complete_esd_orig x _ TransferCerts.sys018_reflection_balanced_complete_esd_unit_ideal
  intro v hv
  simp only [TransferCerts.sys018_reflection_balanced_complete_esd_orig,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed_archive_zero slot_esd ((esInitial 0).map (pin const_esd)) x (unpackSPoly 18 0x400000002)
      (by decide +kernel) (by decide +kernel) (hz 0)
  · exact packed_archive_zero slot_esd ((esInitial 1).map (pin const_esd)) x (unpackSPoly 18 0x10000020000000000000004)
      (by decide +kernel) (by decide +kernel) (hz 1)
  · exact packed_archive_zero slot_esd ((esInitial 2).map (pin const_esd)) x (unpackSPoly 18 0x4010000020000000400000004000000002000001c000000000010401e000000000008401d00000000000800090000000000004017000000000000001e)
      (by decide +kernel) (by decide +kernel) (hz 2)
  · exact packed_archive_zero slot_esd ((esInitial 3).map (pin const_esd)) x (unpackSPoly 18 0x40000001b000000000100001b000000000008401d000000000000401d0000000000000001)
      (by decide +kernel) (by decide +kernel) (hz 3)
  · exact packed_archive_zero slot_esd ((esInitial 4).map (pin const_esd)) x (unpackSPoly 18 0x100001b000000000010001c0000000000080019000000000000001e)
      (by decide +kernel) (by decide +kernel) (hz 4)
  · exact packed_archive_zero slot_esd ((esInitial 5).map (pin const_esd)) x (unpackSPoly 18 0x40100001b000000040010001c0000000400080019000000040000001e000000002000401e0000000020000006000000000108401d000000000100401d0000000001000009000000000018001700000000001040190000000000100005000000000008401200000000000800190000000000004014000000000000000c)
      (by decide +kernel) (by decide +kernel) (hz 5)
  · exact packed_archive_zero slot_esd ((esInitial 6).map (pin const_esd)) x (unpackSPoly 18 0x40008001b000000040000000600000000010040090000000001000014000000000010001600000000000840190000000000080009000000000000400f0000000000000003)
      (by decide +kernel) (by decide +kernel) (hz 6)

#print axioms reject_esd

def const_est : Fin 11 → Option ℤ := ![some (0),some (0),some (0),some (0),none,some (1),some (1),some (0),none,none,none]
def slot_est : Fin 11 → Fin (4+2) := ![0,0,0,0,2,0,0,0,3,4,5]

theorem reject_est (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=0) (e2 : y 2=0) (e3 : y 3=0) (e5 : y 5=1) (e6 : y 6=1) (e7 : y 7=0)
    (h : ∀ j,evalTerms (esInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 4 then (![y 4,y 8,y 9,y 10] : Fin 4 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_est (chartVal x ∘ slot_est) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((0:ℤ):K)
      simpa using e1
    · change y 2=((0:ℤ):K)
      simpa using e2
    · change y 3=((0:ℤ):K)
      simpa using e3
    · rfl
    · change y 5=((1:ℤ):K)
      simpa using e5
    · change y 6=((1:ℤ):K)
      simpa using e6
    · change y 7=((0:ℤ):K)
      simpa using e7
    · rfl
    · rfl
    · rfl
  have hz := prepare h const_est slot_est x hv
  exact rejectNumber slot_est ((esInitial 4).map (pin const_est)) x (hz 4) 5
    (by decide +kernel) (by decide +kernel) (by decide)

#print axioms reject_est

def const_esc : Fin 11 → Option ℤ := ![some (0),some (0),some (0),some (0),none,some (1),some (0),some (0),some (1),none,none]
def slot_esc : Fin 11 → Fin (3+2) := ![0,0,0,0,2,0,0,0,0,3,4]

theorem reject_esc (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=0) (e2 : y 2=0) (e3 : y 3=0) (e5 : y 5=1) (e6 : y 6=0) (e7 : y 7=0) (e8 : y 8=1)
    (h : ∀ j,evalTerms (esInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 3 then (![y 4,y 9,y 10] : Fin 3 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_esc (chartVal x ∘ slot_esc) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((0:ℤ):K)
      simpa using e1
    · change y 2=((0:ℤ):K)
      simpa using e2
    · change y 3=((0:ℤ):K)
      simpa using e3
    · rfl
    · change y 5=((1:ℤ):K)
      simpa using e5
    · change y 6=((0:ℤ):K)
      simpa using e6
    · change y 7=((0:ℤ):K)
      simpa using e7
    · change y 8=((1:ℤ):K)
      simpa using e8
    · rfl
    · rfl
  have hz := prepare h const_esc slot_esc x hv
  exact rejectNumber slot_esc ((esInitial 1).map (pin const_esc)) x (hz 1) 7
    (by decide +kernel) (by decide +kernel) (by decide)

#print axioms reject_esc

def const_ess : Fin 11 → Option ℤ := ![some (0),some (0),some (0),some (0),none,some (1),some (0),some (0),some (0),some (1),none]
def slot_ess : Fin 11 → Fin (2+2) := ![0,0,0,0,2,0,0,0,0,0,3]

theorem reject_ess (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=0) (e2 : y 2=0) (e3 : y 3=0) (e5 : y 5=1) (e6 : y 6=0) (e7 : y 7=0) (e8 : y 8=0) (e9 : y 9=1)
    (h : ∀ j,evalTerms (esInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 2 then (![y 4,y 10] : Fin 2 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_ess (chartVal x ∘ slot_ess) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((0:ℤ):K)
      simpa using e1
    · change y 2=((0:ℤ):K)
      simpa using e2
    · change y 3=((0:ℤ):K)
      simpa using e3
    · rfl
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
    · rfl
  have hz := prepare h const_ess slot_ess x hv
  exact rejectNumber slot_ess ((esInitial 2).map (pin const_ess)) x (hz 2) 5
    (by decide +kernel) (by decide +kernel) (by decide)

#print axioms reject_ess

def const_esr : Fin 11 → Option ℤ := ![some (0),some (0),some (0),some (0),none,some (1),some (0),some (0),some (0),some (0),some (1)]
def slot_esr : Fin 11 → Fin (1+2) := ![0,0,0,0,2,0,0,0,0,0,0]

theorem reject_esr (y : Fin 11 → K)
    (e0 : y 0=0) (e1 : y 1=0) (e2 : y 2=0) (e3 : y 3=0) (e5 : y 5=1) (e6 : y 6=0) (e7 : y 7=0) (e8 : y 8=0) (e9 : y 9=0) (e10 : y 10=1)
    (h : ∀ j,evalTerms (esInitial j) y=0) : False := by
  let x : ℕ → K := fun i => if hi : i < 1 then (![y 4] : Fin 1 → K) ⟨i,hi⟩ else 0
  have hv : y=setAt const_esr (chartVal x ∘ slot_esr) := by
    funext i
    fin_cases i
    · change y 0=((0:ℤ):K)
      simpa using e0
    · change y 1=((0:ℤ):K)
      simpa using e1
    · change y 2=((0:ℤ):K)
      simpa using e2
    · change y 3=((0:ℤ):K)
      simpa using e3
    · rfl
    · change y 5=((1:ℤ):K)
      simpa using e5
    · change y 6=((0:ℤ):K)
      simpa using e6
    · change y 7=((0:ℤ):K)
      simpa using e7
    · change y 8=((0:ℤ):K)
      simpa using e8
    · change y 9=((0:ℤ):K)
      simpa using e9
    · change y 10=((1:ℤ):K)
      simpa using e10
  have hz := prepare h const_esr slot_esr x hv
  exact rejectNumber slot_esr ((esInitial 0).map (pin const_esr)) x (hz 0) 7
    (by decide +kernel) (by decide +kernel) (by decide)

#print axioms reject_esr
end
end MultiplicationBudget.BReflection.Balanced.Blowup
