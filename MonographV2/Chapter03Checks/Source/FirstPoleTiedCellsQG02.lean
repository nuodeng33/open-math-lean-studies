import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch03
import BReflection.TransferCerts.Batch09
import BReflection.TransferCerts.Batch04
import BReflection.TransferCerts.Batch07

/-! The inverse constraints give necessary zero coordinates in the exceptional corners. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qxar10_f : Mode := ⟨true,true,true,false⟩
def slot_qxar10_f : Fin 11 → Fin (5+2) := ![1,0,0,2,0,1,3,1,4,5,1]

theorem consume_qxar10_f {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 4*x 0=1)
    (hz : ∀ j,evalTerms (face mode_qxar10_f j) (chartVal x ∘ slot_qxar10_f)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=5) TransferCerts.sys092_reflection_balanced_complete_qxar10_f_orig x
  · intro raw hr
    simp only [TransferCerts.sys092_reflection_balanced_complete_qxar10_f_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxar10_f (face mode_qxar10_f 1) x (unpackSPoly 5 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qxar10_f (face mode_qxar10_f 4) x (unpackSPoly 5 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qxar10_f (face mode_qxar10_f 5) x (unpackSPoly 5 0x21000002000000000010401e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxar10_f (face mode_qxar10_f 6) x (unpackSPoly 5 0x1000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxar10_f (face mode_qxar10_f 7) x (unpackSPoly 5 0x100001b000000000008401d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxar10_f (face mode_qxar10_f 8) x (unpackSPoly 5 0x2010001c000000000108401d0000000000180017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxar10_f (face mode_qxar10_f 9) x (unpackSPoly 5 0x10001c)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxar10_f (face mode_qxar10_f 10) x (unpackSPoly 5 0x2008001b00000000010040090000000000100016)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys092_reflection_balanced_complete_qxar10_f_unit_ideal

theorem reject_qxar10_f {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=1) (c7 : y 7=1) (c10 : y 10=1) (ne : y 3≠0)
    (hz : ∀ j,evalTerms (face mode_qxar10_f j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 6,y 8,y 9,(y 3)⁻¹] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxar10_f := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · rfl
    · exact c7
    · rfl
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qxar10_f x (show (y 3)⁻¹*y 3=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qxar10_f

def mode_qxar10_s : Mode := ⟨true,true,true,false⟩
def slot_qxar10_s : Fin 11 → Fin (5+2) := ![1,0,0,2,0,1,3,1,4,5,1]

theorem consume_qxar10_s {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 4*x 3=1)
    (hz : ∀ j,evalTerms (face mode_qxar10_s j) (chartVal x ∘ slot_qxar10_s)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=5) TransferCerts.sys093_reflection_balanced_complete_qxar10_s_orig x
  · intro raw hr
    simp only [TransferCerts.sys093_reflection_balanced_complete_qxar10_s_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxar10_s (face mode_qxar10_s 1) x (unpackSPoly 5 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qxar10_s (face mode_qxar10_s 4) x (unpackSPoly 5 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qxar10_s (face mode_qxar10_s 5) x (unpackSPoly 5 0x21000002000000000010401e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxar10_s (face mode_qxar10_s 6) x (unpackSPoly 5 0x1000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxar10_s (face mode_qxar10_s 7) x (unpackSPoly 5 0x100001b000000000008401d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxar10_s (face mode_qxar10_s 8) x (unpackSPoly 5 0x2010001c000000000108401d0000000000180017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxar10_s (face mode_qxar10_s 9) x (unpackSPoly 5 0x10001c)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxar10_s (face mode_qxar10_s 10) x (unpackSPoly 5 0x2008001b00000000010040090000000000100016)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys093_reflection_balanced_complete_qxar10_s_unit_ideal

theorem reject_qxar10_s {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=1) (c7 : y 7=1) (c10 : y 10=1) (ne : y 9≠0)
    (hz : ∀ j,evalTerms (face mode_qxar10_s j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 6,y 8,y 9,(y 9)⁻¹] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxar10_s := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · rfl
    · exact c7
    · rfl
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qxar10_s x (show (y 9)⁻¹*y 9=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qxar10_s

def mode_qxar10_t : Mode := ⟨true,true,true,false⟩
def slot_qxar10_t : Fin 11 → Fin (5+2) := ![1,0,0,2,0,1,3,1,4,5,1]

theorem consume_qxar10_t {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 4*x 1=1)
    (hz : ∀ j,evalTerms (face mode_qxar10_t j) (chartVal x ∘ slot_qxar10_t)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=5) TransferCerts.sys094_reflection_balanced_complete_qxar10_t_orig x
  · intro raw hr
    simp only [TransferCerts.sys094_reflection_balanced_complete_qxar10_t_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxar10_t (face mode_qxar10_t 1) x (unpackSPoly 5 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qxar10_t (face mode_qxar10_t 4) x (unpackSPoly 5 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qxar10_t (face mode_qxar10_t 5) x (unpackSPoly 5 0x21000002000000000010401e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxar10_t (face mode_qxar10_t 6) x (unpackSPoly 5 0x1000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxar10_t (face mode_qxar10_t 7) x (unpackSPoly 5 0x100001b000000000008401d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxar10_t (face mode_qxar10_t 8) x (unpackSPoly 5 0x2010001c000000000108401d0000000000180017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxar10_t (face mode_qxar10_t 9) x (unpackSPoly 5 0x10001c)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxar10_t (face mode_qxar10_t 10) x (unpackSPoly 5 0x2008001b00000000010040090000000000100016)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys094_reflection_balanced_complete_qxar10_t_unit_ideal

theorem reject_qxar10_t {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=1) (c7 : y 7=1) (c10 : y 10=1) (ne : y 6≠0)
    (hz : ∀ j,evalTerms (face mode_qxar10_t j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 6,y 8,y 9,(y 6)⁻¹] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxar10_t := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · exact c4
    · exact c5
    · rfl
    · exact c7
    · rfl
    · rfl
    · exact c10
  rw [he] at hz
  exact consume_qxar10_t x (show (y 6)⁻¹*y 6=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qxar10_t

def mode_qxsb10_c : Mode := ⟨true,true,true,false⟩
def slot_qxsb10_c : Fin 11 → Fin (5+2) := ![0,1,0,0,2,1,3,1,4,1,5]

theorem consume_qxsb10_c {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 4*x 2=1)
    (hz : ∀ j,evalTerms (face mode_qxsb10_c j) (chartVal x ∘ slot_qxsb10_c)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=5) TransferCerts.sys097_reflection_balanced_complete_qxsb10_c_orig x
  · intro raw hr
    simp only [TransferCerts.sys097_reflection_balanced_complete_qxsb10_c_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxsb10_c (face mode_qxsb10_c 2) x (unpackSPoly 5 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qxsb10_c (face mode_qxsb10_c 4) x (unpackSPoly 5 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qxsb10_c (face mode_qxsb10_c 5) x (unpackSPoly 5 0x1000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxsb10_c (face mode_qxsb10_c 6) x (unpackSPoly 5 0x21000002000000000010401e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxsb10_c (face mode_qxsb10_c 7) x (unpackSPoly 5 0x100001b000000000008401d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxsb10_c (face mode_qxsb10_c 8) x (unpackSPoly 5 0x10001c)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxsb10_c (face mode_qxsb10_c 9) x (unpackSPoly 5 0x2010001c000000000108401d0000000000180017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxsb10_c (face mode_qxsb10_c 10) x (unpackSPoly 5 0x2008001b00000000010040090000000000100016)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys097_reflection_balanced_complete_qxsb10_c_unit_ideal

theorem reject_qxsb10_c {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=0) (c5 : y 5=1) (c7 : y 7=1) (c9 : y 9=1) (ne : y 8≠0)
    (hz : ∀ j,evalTerms (face mode_qxsb10_c j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 4,y 6,y 8,y 10,(y 8)⁻¹] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsb10_c := by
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
  exact consume_qxsb10_c x (show (y 8)⁻¹*y 8=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qxsb10_c

def mode_qxsb10_g : Mode := ⟨true,true,true,false⟩
def slot_qxsb10_g : Fin 11 → Fin (5+2) := ![0,1,0,0,2,1,3,1,4,1,5]

theorem consume_qxsb10_g {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 4*x 0=1)
    (hz : ∀ j,evalTerms (face mode_qxsb10_g j) (chartVal x ∘ slot_qxsb10_g)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=5) TransferCerts.sys098_reflection_balanced_complete_qxsb10_g_orig x
  · intro raw hr
    simp only [TransferCerts.sys098_reflection_balanced_complete_qxsb10_g_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxsb10_g (face mode_qxsb10_g 2) x (unpackSPoly 5 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qxsb10_g (face mode_qxsb10_g 4) x (unpackSPoly 5 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qxsb10_g (face mode_qxsb10_g 5) x (unpackSPoly 5 0x1000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxsb10_g (face mode_qxsb10_g 6) x (unpackSPoly 5 0x21000002000000000010401e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxsb10_g (face mode_qxsb10_g 7) x (unpackSPoly 5 0x100001b000000000008401d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxsb10_g (face mode_qxsb10_g 8) x (unpackSPoly 5 0x10001c)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxsb10_g (face mode_qxsb10_g 9) x (unpackSPoly 5 0x2010001c000000000108401d0000000000180017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxsb10_g (face mode_qxsb10_g 10) x (unpackSPoly 5 0x2008001b00000000010040090000000000100016)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys098_reflection_balanced_complete_qxsb10_g_unit_ideal

theorem reject_qxsb10_g {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=0) (c1 : y 1=1) (c2 : y 2=0) (c3 : y 3=0) (c5 : y 5=1) (c7 : y 7=1) (c9 : y 9=1) (ne : y 4≠0)
    (hz : ∀ j,evalTerms (face mode_qxsb10_g j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 4,y 6,y 8,y 10,(y 4)⁻¹] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxsb10_g := by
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
  exact consume_qxsb10_g x (show (y 4)⁻¹*y 4=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qxsb10_g

end
end MultiplicationBudget.BReflection.Balanced
