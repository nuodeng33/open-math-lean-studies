import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch13
import BReflection.TransferCerts.Batch01
import BReflection.TransferCerts.Batch05
import BReflection.TransferCerts.Batch06

/-! The inverse constraints give necessary zero coordinates in the exceptional corners. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qtab11_r : Mode := ⟨true,true,true,true⟩
def slot_qtab11_r : Fin 11 → Fin (5+2) := ![1,1,0,2,3,0,1,1,1,4,5]

theorem consume_qtab11_r {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 4*x 3=1)
    (hz : ∀ j,evalTerms (face mode_qtab11_r j) (chartVal x ∘ slot_qtab11_r)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=6) TransferCerts.sys082_reflection_balanced_complete_qtab11_r_orig x
  · intro raw hr
    simp only [TransferCerts.sys082_reflection_balanced_complete_qtab11_r_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qtab11_r (face mode_qtab11_r 0) x (unpackSPoly 6 0x8400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qtab11_r (face mode_qtab11_r 1) x (unpackSPoly 6 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qtab11_r (face mode_qtab11_r 2) x (unpackSPoly 6 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qtab11_r (face mode_qtab11_r 3) x (unpackSPoly 6 0x800030000000000004003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qtab11_r (face mode_qtab11_r 5) x (unpackSPoly 6 0x1000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qtab11_r (face mode_qtab11_r 6) x (unpackSPoly 6 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qtab11_r (face mode_qtab11_r 7) x (unpackSPoly 6 0x2000001b000000000100001b0000000000084014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qtab11_r (face mode_qtab11_r 8) x (unpackSPoly 6 0x401d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qtab11_r (face mode_qtab11_r 9) x (unpackSPoly 6 0x8001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qtab11_r (face mode_qtab11_r 10) x (unpackSPoly 6 0x20004009000000000108000900000000000800190000000000004019)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys082_reflection_balanced_complete_qtab11_r_unit_ideal

theorem reject_qtab11_r {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1) (ne : y 10≠0)
    (hz : ∀ j,evalTerms (face mode_qtab11_r j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 4,y 9,y 10,(y 10)⁻¹] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtab11_r := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · rfl
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qtab11_r x (show (y 10)⁻¹*y 10=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qtab11_r

def mode_qtab11_s : Mode := ⟨true,true,true,true⟩
def slot_qtab11_s : Fin 11 → Fin (5+2) := ![1,1,0,2,3,0,1,1,1,4,5]

theorem consume_qtab11_s {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 4*x 2=1)
    (hz : ∀ j,evalTerms (face mode_qtab11_s j) (chartVal x ∘ slot_qtab11_s)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=6) TransferCerts.sys083_reflection_balanced_complete_qtab11_s_orig x
  · intro raw hr
    simp only [TransferCerts.sys083_reflection_balanced_complete_qtab11_s_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qtab11_s (face mode_qtab11_s 0) x (unpackSPoly 6 0x8400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qtab11_s (face mode_qtab11_s 1) x (unpackSPoly 6 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qtab11_s (face mode_qtab11_s 2) x (unpackSPoly 6 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qtab11_s (face mode_qtab11_s 3) x (unpackSPoly 6 0x800030000000000004003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qtab11_s (face mode_qtab11_s 5) x (unpackSPoly 6 0x1000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qtab11_s (face mode_qtab11_s 6) x (unpackSPoly 6 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qtab11_s (face mode_qtab11_s 7) x (unpackSPoly 6 0x2000001b000000000100001b0000000000084014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qtab11_s (face mode_qtab11_s 8) x (unpackSPoly 6 0x401d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qtab11_s (face mode_qtab11_s 9) x (unpackSPoly 6 0x8001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qtab11_s (face mode_qtab11_s 10) x (unpackSPoly 6 0x20004009000000000108000900000000000800190000000000004019)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys083_reflection_balanced_complete_qtab11_s_unit_ideal

theorem reject_qtab11_s {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1) (ne : y 9≠0)
    (hz : ∀ j,evalTerms (face mode_qtab11_s j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 4,y 9,y 10,(y 9)⁻¹] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtab11_s := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · rfl
    · exact c5
    · exact c6
    · exact c7
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qtab11_s x (show (y 9)⁻¹*y 9=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qtab11_s

def mode_qxab00_c : Mode := ⟨true,true,false,false⟩
def slot_qxab00_c : Fin 11 → Fin (8+2) := ![1,1,0,2,3,1,4,5,6,7,8]

theorem consume_qxab00_c {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 7*x 4=1)
    (hz : ∀ j,evalTerms (face mode_qxab00_c j) (chartVal x ∘ slot_qxab00_c)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=143) TransferCerts.sys086_reflection_balanced_complete_qxab00_c_orig x
  · intro raw hr
    simp only [TransferCerts.sys086_reflection_balanced_complete_qxab00_c_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxab00_c (face mode_qxab00_c 0) x (unpackSPoly 143 0x8400b000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qxab00_c (face mode_qxab00_c 1) x (unpackSPoly 143 0x800000001e0000000020004001000000000000400c0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qxab00_c (face mode_qxab00_c 2) x (unpackSPoly 143 0x10000000001e0000000020080001000000000008000c0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qxab00_c (face mode_qxab00_c 3) x (unpackSPoly 143 0x10000000000500000080000000050000000020080003000000002000400300000000200000020000000000084016000000000008000200000000000040020000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qxab00_c (face mode_qxab00_c 4) x (unpackSPoly 143 0x10800000000200000004000000160000000001084014)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qxab00_c (face mode_qxab00_c 5) x (unpackSPoly 143 0x8400000002000000000200401e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxab00_c (face mode_qxab00_c 6) x (unpackSPoly 143 0x100400000002000000000208001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxab00_c (face mode_qxab00_c 7) x (unpackSPoly 143 0x10040000001b000010000100401d000000840000001b000000800108001d000000040008401400000000020800190000000002004019000000000200001d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxab00_c (face mode_qxab00_c 8) x (unpackSPoly 143 0x800200001c000000040100401d0000000003000017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxab00_c (face mode_qxab00_c 9) x (unpackSPoly 143 0x10000200001c000000040108001d0000000003000017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxab00_c (face mode_qxab00_c 10) x (unpackSPoly 143 0x10800100001b00001004000040090000100002000016000000840008000900000080020000160000000401080019000000040100401900000004010000120000000003000017)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys086_reflection_balanced_complete_qxab00_c_unit_ideal

theorem reject_qxab00_c {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=1) (ne : y 8≠0)
    (hz : ∀ j,evalTerms (face mode_qxab00_c j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 8 then (![y 3,y 4,y 6,y 7,y 8,y 9,y 10,(y 8)⁻¹] : Fin 8 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxab00_c := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · rfl
    · exact c5
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxab00_c x (show (y 8)⁻¹*y 8=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qxab00_c

def mode_qxab00_t : Mode := ⟨true,true,false,false⟩
def slot_qxab00_t : Fin 11 → Fin (8+2) := ![1,1,0,2,3,1,4,5,6,7,8]

theorem consume_qxab00_t {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 7*x 2=1)
    (hz : ∀ j,evalTerms (face mode_qxab00_t j) (chartVal x ∘ slot_qxab00_t)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=193) TransferCerts.sys087_reflection_balanced_complete_qxab00_t_orig x
  · intro raw hr
    simp only [TransferCerts.sys087_reflection_balanced_complete_qxab00_t_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxab00_t (face mode_qxab00_t 0) x (unpackSPoly 193 0x8400b000000000000000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qxab00_t (face mode_qxab00_t 1) x (unpackSPoly 193 0x800000001e0000000020004001000000000000400c0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qxab00_t (face mode_qxab00_t 2) x (unpackSPoly 193 0x10000000001e0000000020080001000000000008000c0000000000000017)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qxab00_t (face mode_qxab00_t 3) x (unpackSPoly 193 0x10000000000500000080000000050000000020080003000000002000400300000000200000020000000000084016000000000008000200000000000040020000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qxab00_t (face mode_qxab00_t 4) x (unpackSPoly 193 0x10800000000200000004000000160000000001084014)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qxab00_t (face mode_qxab00_t 5) x (unpackSPoly 193 0x8400000002000000000200401e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxab00_t (face mode_qxab00_t 6) x (unpackSPoly 193 0x100400000002000000000208001e)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxab00_t (face mode_qxab00_t 7) x (unpackSPoly 193 0x10040000001b000010000100401d000000840000001b000000800108001d000000040008401400000000020800190000000002004019000000000200001d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxab00_t (face mode_qxab00_t 8) x (unpackSPoly 193 0x800200001c000000040100401d0000000003000017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxab00_t (face mode_qxab00_t 9) x (unpackSPoly 193 0x10000200001c000000040108001d0000000003000017)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxab00_t (face mode_qxab00_t 10) x (unpackSPoly 193 0x10800100001b00001004000040090000100002000016000000840008000900000080020000160000000401080019000000040100401900000004010000120000000003000017)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys087_reflection_balanced_complete_qxab00_t_unit_ideal

theorem reject_qxab00_t {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=1) (ne : y 6≠0)
    (hz : ∀ j,evalTerms (face mode_qxab00_t j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 8 then (![y 3,y 4,y 6,y 7,y 8,y 9,y 10,(y 6)⁻¹] : Fin 8 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxab00_t := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · rfl
    · rfl
    · exact c5
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_qxab00_t x (show (y 6)⁻¹*y 6=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qxab00_t

def mode_qxar10_c : Mode := ⟨true,true,true,false⟩
def slot_qxar10_c : Fin 11 → Fin (5+2) := ![1,0,0,2,0,1,3,1,4,5,1]

theorem consume_qxar10_c {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 4*x 2=1)
    (hz : ∀ j,evalTerms (face mode_qxar10_c j) (chartVal x ∘ slot_qxar10_c)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=5) TransferCerts.sys091_reflection_balanced_complete_qxar10_c_orig x
  · intro raw hr
    simp only [TransferCerts.sys091_reflection_balanced_complete_qxar10_c_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qxar10_c (face mode_qxar10_c 1) x (unpackSPoly 5 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qxar10_c (face mode_qxar10_c 4) x (unpackSPoly 5 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_qxar10_c (face mode_qxar10_c 5) x (unpackSPoly 5 0x21000002000000000010401e)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qxar10_c (face mode_qxar10_c 6) x (unpackSPoly 5 0x1000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qxar10_c (face mode_qxar10_c 7) x (unpackSPoly 5 0x100001b000000000008401d)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qxar10_c (face mode_qxar10_c 8) x (unpackSPoly 5 0x2010001c000000000108401d0000000000180017)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qxar10_c (face mode_qxar10_c 9) x (unpackSPoly 5 0x10001c)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qxar10_c (face mode_qxar10_c 10) x (unpackSPoly 5 0x2008001b00000000010040090000000000100016)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys091_reflection_balanced_complete_qxar10_c_unit_ideal

theorem reject_qxar10_c {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c2 : y 2=0) (c4 : y 4=0) (c5 : y 5=1) (c7 : y 7=1) (c10 : y 10=1) (ne : y 8≠0)
    (hz : ∀ j,evalTerms (face mode_qxar10_c j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 6,y 8,y 9,(y 8)⁻¹] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qxar10_c := by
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
  exact consume_qxar10_c x (show (y 8)⁻¹*y 8=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qxar10_c

end
end MultiplicationBudget.BReflection.Balanced
