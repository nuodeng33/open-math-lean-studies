import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch08
import BReflection.TransferCerts.Batch02
import BReflection.TransferCerts.Batch05
import BReflection.TransferCerts.Batch13
import BReflection.TransferCerts.Batch03

/-! The inverse constraints give necessary zero coordinates in the exceptional corners. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_qtab01_g : Mode := ⟨true,true,false,true⟩
def slot_qtab01_g : Fin 11 → Fin (6+2) := ![1,1,0,2,3,0,1,4,1,5,6]

theorem consume_qtab01_g {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 5*x 1=1)
    (hz : ∀ j,evalTerms (face mode_qtab01_g j) (chartVal x ∘ slot_qtab01_g)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=6) TransferCerts.sys076_reflection_balanced_complete_qtab01_g_orig x
  · intro raw hr
    simp only [TransferCerts.sys076_reflection_balanced_complete_qtab01_g_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qtab01_g (face mode_qtab01_g 0) x (unpackSPoly 6 0x8400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qtab01_g (face mode_qtab01_g 1) x (unpackSPoly 6 0x1004001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qtab01_g (face mode_qtab01_g 2) x (unpackSPoly 6 0x1080001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qtab01_g (face mode_qtab01_g 3) x (unpackSPoly 6 0x10800030000000001004003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qtab01_g (face mode_qtab01_g 5) x (unpackSPoly 6 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qtab01_g (face mode_qtab01_g 6) x (unpackSPoly 6 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qtab01_g (face mode_qtab01_g 7) x (unpackSPoly 6 0x40000001b000000002000001b0000000000084014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qtab01_g (face mode_qtab01_g 8) x (unpackSPoly 6 0x401d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qtab01_g (face mode_qtab01_g 9) x (unpackSPoly 6 0x8001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qtab01_g (face mode_qtab01_g 10) x (unpackSPoly 6 0x400004009000000002008000900000000000800190000000000004019)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys076_reflection_balanced_complete_qtab01_g_unit_ideal

theorem reject_qtab01_g {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1) (ne : y 4≠0)
    (hz : ∀ j,evalTerms (face mode_qtab01_g j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 3,y 4,y 7,y 9,y 10,(y 4)⁻¹] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtab01_g := by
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
  exact consume_qtab01_g x (show (y 4)⁻¹*y 4=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qtab01_g

def mode_qtab01_r : Mode := ⟨true,true,false,true⟩
def slot_qtab01_r : Fin 11 → Fin (6+2) := ![1,1,0,2,3,0,1,4,1,5,6]

theorem consume_qtab01_r {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 5*x 4=1)
    (hz : ∀ j,evalTerms (face mode_qtab01_r j) (chartVal x ∘ slot_qtab01_r)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=6) TransferCerts.sys077_reflection_balanced_complete_qtab01_r_orig x
  · intro raw hr
    simp only [TransferCerts.sys077_reflection_balanced_complete_qtab01_r_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qtab01_r (face mode_qtab01_r 0) x (unpackSPoly 6 0x8400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qtab01_r (face mode_qtab01_r 1) x (unpackSPoly 6 0x1004001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qtab01_r (face mode_qtab01_r 2) x (unpackSPoly 6 0x1080001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qtab01_r (face mode_qtab01_r 3) x (unpackSPoly 6 0x10800030000000001004003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qtab01_r (face mode_qtab01_r 5) x (unpackSPoly 6 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qtab01_r (face mode_qtab01_r 6) x (unpackSPoly 6 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qtab01_r (face mode_qtab01_r 7) x (unpackSPoly 6 0x40000001b000000002000001b0000000000084014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qtab01_r (face mode_qtab01_r 8) x (unpackSPoly 6 0x401d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qtab01_r (face mode_qtab01_r 9) x (unpackSPoly 6 0x8001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qtab01_r (face mode_qtab01_r 10) x (unpackSPoly 6 0x400004009000000002008000900000000000800190000000000004019)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys077_reflection_balanced_complete_qtab01_r_unit_ideal

theorem reject_qtab01_r {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1) (ne : y 10≠0)
    (hz : ∀ j,evalTerms (face mode_qtab01_r j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 3,y 4,y 7,y 9,y 10,(y 10)⁻¹] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtab01_r := by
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
  exact consume_qtab01_r x (show (y 10)⁻¹*y 10=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qtab01_r

def mode_qtab01_s : Mode := ⟨true,true,false,true⟩
def slot_qtab01_s : Fin 11 → Fin (6+2) := ![1,1,0,2,3,0,1,4,1,5,6]

theorem consume_qtab01_s {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 5*x 3=1)
    (hz : ∀ j,evalTerms (face mode_qtab01_s j) (chartVal x ∘ slot_qtab01_s)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=6) (uFuel:=6) TransferCerts.sys078_reflection_balanced_complete_qtab01_s_orig x
  · intro raw hr
    simp only [TransferCerts.sys078_reflection_balanced_complete_qtab01_s_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qtab01_s (face mode_qtab01_s 0) x (unpackSPoly 6 0x8400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qtab01_s (face mode_qtab01_s 1) x (unpackSPoly 6 0x1004001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qtab01_s (face mode_qtab01_s 2) x (unpackSPoly 6 0x1080001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qtab01_s (face mode_qtab01_s 3) x (unpackSPoly 6 0x10800030000000001004003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qtab01_s (face mode_qtab01_s 5) x (unpackSPoly 6 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qtab01_s (face mode_qtab01_s 6) x (unpackSPoly 6 0x400000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qtab01_s (face mode_qtab01_s 7) x (unpackSPoly 6 0x40000001b000000002000001b0000000000084014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qtab01_s (face mode_qtab01_s 8) x (unpackSPoly 6 0x401d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qtab01_s (face mode_qtab01_s 9) x (unpackSPoly 6 0x8001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qtab01_s (face mode_qtab01_s 10) x (unpackSPoly 6 0x400004009000000002008000900000000000800190000000000004019)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys078_reflection_balanced_complete_qtab01_s_unit_ideal

theorem reject_qtab01_s {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=0) (c6 : y 6=1) (c8 : y 8=1) (ne : y 9≠0)
    (hz : ∀ j,evalTerms (face mode_qtab01_s j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 6 then (![y 3,y 4,y 7,y 9,y 10,(y 9)⁻¹] : Fin 6 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtab01_s := by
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
  exact consume_qtab01_s x (show (y 9)⁻¹*y 9=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qtab01_s

def mode_qtab11_f : Mode := ⟨true,true,true,true⟩
def slot_qtab11_f : Fin 11 → Fin (5+2) := ![1,1,0,2,3,0,1,1,1,4,5]

theorem consume_qtab11_f {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 4*x 0=1)
    (hz : ∀ j,evalTerms (face mode_qtab11_f j) (chartVal x ∘ slot_qtab11_f)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=6) TransferCerts.sys080_reflection_balanced_complete_qtab11_f_orig x
  · intro raw hr
    simp only [TransferCerts.sys080_reflection_balanced_complete_qtab11_f_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qtab11_f (face mode_qtab11_f 0) x (unpackSPoly 6 0x8400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qtab11_f (face mode_qtab11_f 1) x (unpackSPoly 6 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qtab11_f (face mode_qtab11_f 2) x (unpackSPoly 6 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qtab11_f (face mode_qtab11_f 3) x (unpackSPoly 6 0x800030000000000004003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qtab11_f (face mode_qtab11_f 5) x (unpackSPoly 6 0x1000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qtab11_f (face mode_qtab11_f 6) x (unpackSPoly 6 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qtab11_f (face mode_qtab11_f 7) x (unpackSPoly 6 0x2000001b000000000100001b0000000000084014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qtab11_f (face mode_qtab11_f 8) x (unpackSPoly 6 0x401d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qtab11_f (face mode_qtab11_f 9) x (unpackSPoly 6 0x8001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qtab11_f (face mode_qtab11_f 10) x (unpackSPoly 6 0x20004009000000000108000900000000000800190000000000004019)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys080_reflection_balanced_complete_qtab11_f_unit_ideal

theorem reject_qtab11_f {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1) (ne : y 3≠0)
    (hz : ∀ j,evalTerms (face mode_qtab11_f j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 4,y 9,y 10,(y 3)⁻¹] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtab11_f := by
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
  exact consume_qtab11_f x (show (y 3)⁻¹*y 3=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qtab11_f

def mode_qtab11_g : Mode := ⟨true,true,true,true⟩
def slot_qtab11_g : Fin 11 → Fin (5+2) := ![1,1,0,2,3,0,1,1,1,4,5]

theorem consume_qtab11_g {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 4*x 1=1)
    (hz : ∀ j,evalTerms (face mode_qtab11_g j) (chartVal x ∘ slot_qtab11_g)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=5) (uFuel:=6) TransferCerts.sys081_reflection_balanced_complete_qtab11_g_orig x
  · intro raw hr
    simp only [TransferCerts.sys081_reflection_balanced_complete_qtab11_g_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_qtab11_g (face mode_qtab11_g 0) x (unpackSPoly 6 0x8400b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_qtab11_g (face mode_qtab11_g 1) x (unpackSPoly 6 0x4001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_qtab11_g (face mode_qtab11_g 2) x (unpackSPoly 6 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_qtab11_g (face mode_qtab11_g 3) x (unpackSPoly 6 0x800030000000000004003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_qtab11_g (face mode_qtab11_g 5) x (unpackSPoly 6 0x1000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_qtab11_g (face mode_qtab11_g 6) x (unpackSPoly 6 0x20000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_qtab11_g (face mode_qtab11_g 7) x (unpackSPoly 6 0x2000001b000000000100001b0000000000084014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_qtab11_g (face mode_qtab11_g 8) x (unpackSPoly 6 0x401d)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_qtab11_g (face mode_qtab11_g 9) x (unpackSPoly 6 0x8001d)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_qtab11_g (face mode_qtab11_g 10) x (unpackSPoly 6 0x20004009000000000108000900000000000800190000000000004019)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys081_reflection_balanced_complete_qtab11_g_unit_ideal

theorem reject_qtab11_g {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=1) (c2 : y 2=0) (c5 : y 5=0) (c6 : y 6=1) (c7 : y 7=1) (c8 : y 8=1) (ne : y 4≠0)
    (hz : ∀ j,evalTerms (face mode_qtab11_g j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 5 then (![y 3,y 4,y 9,y 10,(y 4)⁻¹] : Fin 5 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_qtab11_g := by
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
  exact consume_qtab11_g x (show (y 4)⁻¹*y 4=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_qtab11_g

end
end MultiplicationBudget.BReflection.Balanced
