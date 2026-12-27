import FirstPoleTiedLayer
import FirstPoleTiedRead
import BReflection.TransferResidueConsumer
import BReflection.TransferCerts.Batch02
import BReflection.TransferCerts.Batch08
import BReflection.TransferCerts.Batch11
import BReflection.TransferCerts.Batch12
import BReflection.TransferCerts.Batch04
import BReflection.TransferCerts.Batch10

/-! At the first even pivot the first odd coordinate vanishes in the residue field. The exceptional inverse tests both g and x. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 66000000

open Ninth (chartVal)

def mode_au01r : Mode := ⟨false,false,false,true⟩
def slot_au01r : Fin 11 → Fin (9+2) := ![1,0,2,3,4,5,6,7,1,8,9]

theorem consume_au01r {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 8*x 7=1)
    (hz : ∀ j,evalTerms (face mode_au01r j) (chartVal x ∘ slot_au01r)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=9) (uFuel:=22) TransferCerts.sys004_reflection_balanced_complete_au01r_orig x
  · intro raw hr
    simp only [TransferCerts.sys004_reflection_balanced_complete_au01r_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_au01r (face mode_au01r 0) x (unpackSPoly 22 0x108000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_au01r (face mode_au01r 1) x (unpackSPoly 22 0x10002000001e00000080000800010000000060000017000000004008000c00000000400040160000000040000017000000002008400500000000200800100000000020008002000000002000400700000000200000060000000002000015000000000010000a000000000008800200000000000840190000000000080009000000000000c0160000000000008007000000000000400c0000000000000007)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_au01r (face mode_au01r 2) x (unpackSPoly 22 0x200002000001e0000008001000001000000004100000c00000000210040050000000021000010000000000100800200000000010040190000000001000009)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_au01r (face mode_au01r 3) x (unpackSPoly 22 0x2000020000005000000800100000300000000410000020000000021080016000000002100400600000000210000090000000001084002000000000108001b000000000100801c000000000100401c)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_au01r (face mode_au01r 5) x (unpackSPoly 22 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_au01r (face mode_au01r 6) x (unpackSPoly 22 0x2000000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_au01r (face mode_au01r 7) x (unpackSPoly 22 0x200000000001b0000000001080014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_au01r (face mode_au01r 8) x (unpackSPoly 22 0x10000000401b000010000000001d000000040008001d000000000200000a0000000000100015000000000008801d00000000000840060000000000080016000000000000c009000000000000801800000000000040130000000000000018)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_au01r (face mode_au01r 9) x (unpackSPoly 22 0x200000000401b0002000000000006000000040100001d000000000100801d00000000010040060000000001000016)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_au01r (face mode_au01r 10) x (unpackSPoly 22 0x20000000800090002000000004014000200000000000e00001000010000090000000401000019000000000108401d000000000108000400000000010080030000000001004003)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys004_reflection_balanced_complete_au01r_unit_ideal

theorem reject_au01r {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c8 : y 8=1) (ne : y 10≠0)
    (hz : ∀ j,evalTerms (face mode_au01r j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 9 then (![y 2,y 3,y 4,y 5,y 6,y 7,y 9,y 10,(y 10)⁻¹] : Fin 9 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_au01r := by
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
  exact consume_au01r x (show (y 10)⁻¹*y 10=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_au01r

def mode_au01x : Mode := ⟨false,false,false,true⟩
def slot_au01x : Fin 11 → Fin (9+2) := ![1,0,2,3,4,5,6,7,1,8,9]

theorem consume_au01x {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 8*(x 2*x 3)=1)
    (hz : ∀ j,evalTerms (face mode_au01x j) (chartVal x ∘ slot_au01x)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=9) (uFuel:=22) TransferCerts.sys005_reflection_balanced_complete_au01x_orig x
  · intro raw hr
    simp only [TransferCerts.sys005_reflection_balanced_complete_au01x_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_au01x (face mode_au01x 0) x (unpackSPoly 22 0x108000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_au01x (face mode_au01x 1) x (unpackSPoly 22 0x10002000001e00000080000800010000000060000017000000004008000c00000000400040160000000040000017000000002008400500000000200800100000000020008002000000002000400700000000200000060000000002000015000000000010000a000000000008800200000000000840190000000000080009000000000000c0160000000000008007000000000000400c0000000000000007)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_au01x (face mode_au01x 2) x (unpackSPoly 22 0x200002000001e0000008001000001000000004100000c00000000210040050000000021000010000000000100800200000000010040190000000001000009)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_au01x (face mode_au01x 3) x (unpackSPoly 22 0x2000020000005000000800100000300000000410000020000000021080016000000002100400600000000210000090000000001084002000000000108001b000000000100801c000000000100401c)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_au01x (face mode_au01x 5) x (unpackSPoly 22 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_au01x (face mode_au01x 6) x (unpackSPoly 22 0x2000000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_au01x (face mode_au01x 7) x (unpackSPoly 22 0x200000000001b0000000001080014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_au01x (face mode_au01x 8) x (unpackSPoly 22 0x10000000401b000010000000001d000000040008001d000000000200000a0000000000100015000000000008801d00000000000840060000000000080016000000000000c009000000000000801800000000000040130000000000000018)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_au01x (face mode_au01x 9) x (unpackSPoly 22 0x200000000401b0002000000000006000000040100001d000000000100801d00000000010040060000000001000016)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_au01x (face mode_au01x 10) x (unpackSPoly 22 0x20000000800090002000000004014000200000000000e00001000010000090000000401000019000000000108401d000000000108000400000000010080030000000001004003)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys005_reflection_balanced_complete_au01x_unit_ideal

theorem reject_au01x {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c8 : y 8=1) (ne : y 4*y 5≠0)
    (hz : ∀ j,evalTerms (face mode_au01x j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 9 then (![y 2,y 3,y 4,y 5,y 6,y 7,y 9,y 10,(y 4*y 5)⁻¹] : Fin 9 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_au01x := by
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
  exact consume_au01x x (show (y 4*y 5)⁻¹*(y 4*y 5)=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_au01x

def mode_au10g : Mode := ⟨false,false,true,false⟩
def slot_au10g : Fin 11 → Fin (9+2) := ![1,0,2,3,4,5,6,1,7,8,9]

theorem consume_au10g {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 8*x 2=1)
    (hz : ∀ j,evalTerms (face mode_au10g j) (chartVal x ∘ slot_au10g)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=9) (uFuel:=88) TransferCerts.sys006_reflection_balanced_complete_au10g_orig x
  · intro raw hr
    simp only [TransferCerts.sys006_reflection_balanced_complete_au10g_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_au10g (face mode_au10g 0) x (unpackSPoly 88 0x108000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_au10g (face mode_au10g 1) x (unpackSPoly 88 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_au10g (face mode_au10g 2) x (unpackSPoly 88 0x1000001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_au10g (face mode_au10g 3) x (unpackSPoly 88 0x1000003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_au10g (face mode_au10g 4) x (unpackSPoly 88 0x210000000000200000004010800140000000003000008000000000110000700000000010880140000000001084002000000000108001c000000000100c0030000000001008008000000000100401b0000000001000008)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_au10g (face mode_au10g 5) x (unpackSPoly 88 0x4000000000001000020000000001c0000108000000002000010000010000a00001000000840060000100000080006000010000000c004000010000000800d0000100000004019000010000000001a000000080008001e000000040200000a0000000400100015000000040008801d00000004000840060000000400080016000000040000c0090000000400008018000000040000401300000004000000180000000002080011000000000200800a0000000002004001000000000200000e0000000000184009000000000018001d0000000000108007000000000010400c00000000001000060000000000090017000000000008c01e0000000000088019000000000008400a0000000000080014000000000001401e0000000000010003000000000000c0150000000000008018000000000000401d)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_au10g (face mode_au10g 6) x (unpackSPoly 88 0x210000000001b0002008000000002000200000010000a00020000000840060002000000080006000200000000c004000200000000800d0002000000004019000200000000001a0000100001080014000000080100001e000000040108001d000000040100801d000000040100400600000004010000160000000003000011000000000110401b0000000001100016000000000108800100000000010840010000000001010017000000000100c00b000000000100801a00000000010040190000000001000015)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_au10g (face mode_au10g 7) x (unpackSPoly 88 0x210000000401b0002100000000006000200800000001b000200040008001d000200000200000a0002000000100001000200000008801d0002000000084019000200000008000a000200000000c001000200000000801d0002000000000003000010040100001d000010000100801d0000100001004006000010000100001600000080010800140000000801000019000000040108401b0000000401080002000000040100801c000000040100401500000004010000040000000003004011000000000300001b000000000118000a00000000011040110000000001100008000000000108c0060000000001084012000000000108001c000000000101000e000000000100c011000000000100801100000000010040160000000001000002)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_au10g (face mode_au10g 8) x (unpackSPoly 88 0x400000000401d000400000000001e000200040100001d0002000001080009000200000100801d00020000010040060002000001000016000020000008001e00002000000040060000200000000003000010800000401b000010800000001d000010080000001c000010040008001b0000100400008019000010040000401200001004000000040000100002000013000010000010401e00001000001000040000100000088018000010000008400a0000100000080003000010000001001e000010000000c0190000100000008016000010000000400a000010000000000d000000840008001d000000800200000a0000008000100015000000800008801d00000080000840060000008000080016000000800000c0090000008000008018000000800000401300000080000000180000000c000000170000000800084019000000080008001c00000008000080050000000800004003000000080000000a000000040200401d0000000402000016000000040018001e000000040010401b0000000400100001000000040008c0120000000400088006000000040008401d00000004000800160000000400010019000000040000c0180000000400008015000000040000401e0000000400000008000000000210000f00000000020840080000000002080015000000000200c003000000000200800d000000000200400b0000000002000007000000000020001a0000000000188011000000000018400e0000000000180007000000000010c00a000000000010801c0000000000104008000000000010001500000000000940140000000000090019000000000008c01600000000000880120000000000084007000000000008000e000000000001800c000000000001400d0000000000010015000000000000c015000000000000801800000000000040020000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_au10g (face mode_au10g 9) x (unpackSPoly 88 0x21000000800090002100000004014000210000000000e000200800000401b0002008000000006000200080000001c000200040000801900020004000040120002000400000004000200000200001e000200000010401e0002000000100002000200000008801c0002000000084016000200000008000e000200000001001e000200000000c017000200000000801a000200000000400a0002000000000007000020000100001e0000100401000019000010000108401d000010000108000400001000010080030000100001004003000000840100001d000000800100801d0000008001004006000000800100001600000008010040190000000801000010000000040110000e0000000401084019000000040108000c000000040100c012000000040100801600000004010040180000000401000003000000000308001700000000030040140000000003000014000000000118000d0000000001108006000000000110400e000000000110000c000000000108c002000000000108800f000000000108401000000000010800120000000001014014000000000101001a000000000100c0050000000001008012000000000100400a000000000100001a)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_au10g (face mode_au10g 10) x (unpackSPoly 88 0x4000001000014000210040000001b00021000000800040002100000008006000210000000400e000210000000000600020080000800090002008000004014000200800000000e00020008000000160002000400084019000200040008000c00020004000080090002000400004009000200000200401e000200000200001e000200000018001700020000001040020002000000100018000200000008c00f000200000008800f0002000000084016000200000008001d0002000000010003000200000000c01e000200000000801c00020000000040080002000000000013000020000100001e000010800100000900001004010040190000100401000019000010000110000700001000010840020000100001080002000010000100c00f000010000100801a000010000100401600001000010000120000008401000019000000800108401d000000800108000400000080010080030000008001004003000000080100400d000000080100000d000000040110000b00000004010880190000000401084006000000040108000c000000040100c01300000004010080150000000401004013000000040100001c0000000003080007000000000300800a0000000003004014000000000300000a000000000118401e000000000118000a000000000110801e0000000001104016000000000110000a0000000001090018000000000108c00c000000000108800e000000000108401100000000010800190000000001014014000000000101001d000000000100c0160000000001008007000000000100400f0000000001000007)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys006_reflection_balanced_complete_au10g_unit_ideal

theorem reject_au10g {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c7 : y 7=1) (ne : y 4≠0)
    (hz : ∀ j,evalTerms (face mode_au10g j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 9 then (![y 2,y 3,y 4,y 5,y 6,y 8,y 9,y 10,(y 4)⁻¹] : Fin 9 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_au10g := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c7
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_au10g x (show (y 4)⁻¹*y 4=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_au10g

def mode_au10r : Mode := ⟨false,false,true,false⟩
def slot_au10r : Fin 11 → Fin (9+2) := ![1,0,2,3,4,5,6,1,7,8,9]

theorem consume_au10r {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 8*x 7=1)
    (hz : ∀ j,evalTerms (face mode_au10r j) (chartVal x ∘ slot_au10r)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=9) (uFuel:=88) TransferCerts.sys007_reflection_balanced_complete_au10r_orig x
  · intro raw hr
    simp only [TransferCerts.sys007_reflection_balanced_complete_au10r_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_au10r (face mode_au10r 0) x (unpackSPoly 88 0x108000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_au10r (face mode_au10r 1) x (unpackSPoly 88 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_au10r (face mode_au10r 2) x (unpackSPoly 88 0x1000001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_au10r (face mode_au10r 3) x (unpackSPoly 88 0x1000003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_au10r (face mode_au10r 4) x (unpackSPoly 88 0x210000000000200000004010800140000000003000008000000000110000700000000010880140000000001084002000000000108001c000000000100c0030000000001008008000000000100401b0000000001000008)
        (by decide +kernel) (by decide +kernel) (hz 4)
    · exact packed_archive_zero slot_au10r (face mode_au10r 5) x (unpackSPoly 88 0x4000000000001000020000000001c0000108000000002000010000010000a00001000000840060000100000080006000010000000c004000010000000800d0000100000004019000010000000001a000000080008001e000000040200000a0000000400100015000000040008801d00000004000840060000000400080016000000040000c0090000000400008018000000040000401300000004000000180000000002080011000000000200800a0000000002004001000000000200000e0000000000184009000000000018001d0000000000108007000000000010400c00000000001000060000000000090017000000000008c01e0000000000088019000000000008400a0000000000080014000000000001401e0000000000010003000000000000c0150000000000008018000000000000401d)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_au10r (face mode_au10r 6) x (unpackSPoly 88 0x210000000001b0002008000000002000200000010000a00020000000840060002000000080006000200000000c004000200000000800d0002000000004019000200000000001a0000100001080014000000080100001e000000040108001d000000040100801d000000040100400600000004010000160000000003000011000000000110401b0000000001100016000000000108800100000000010840010000000001010017000000000100c00b000000000100801a00000000010040190000000001000015)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_au10r (face mode_au10r 7) x (unpackSPoly 88 0x210000000401b0002100000000006000200800000001b000200040008001d000200000200000a0002000000100001000200000008801d0002000000084019000200000008000a000200000000c001000200000000801d0002000000000003000010040100001d000010000100801d0000100001004006000010000100001600000080010800140000000801000019000000040108401b0000000401080002000000040100801c000000040100401500000004010000040000000003004011000000000300001b000000000118000a00000000011040110000000001100008000000000108c0060000000001084012000000000108001c000000000101000e000000000100c011000000000100801100000000010040160000000001000002)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_au10r (face mode_au10r 8) x (unpackSPoly 88 0x400000000401d000400000000001e000200040100001d0002000001080009000200000100801d00020000010040060002000001000016000020000008001e00002000000040060000200000000003000010800000401b000010800000001d000010080000001c000010040008001b0000100400008019000010040000401200001004000000040000100002000013000010000010401e00001000001000040000100000088018000010000008400a0000100000080003000010000001001e000010000000c0190000100000008016000010000000400a000010000000000d000000840008001d000000800200000a0000008000100015000000800008801d00000080000840060000008000080016000000800000c0090000008000008018000000800000401300000080000000180000000c000000170000000800084019000000080008001c00000008000080050000000800004003000000080000000a000000040200401d0000000402000016000000040018001e000000040010401b0000000400100001000000040008c0120000000400088006000000040008401d00000004000800160000000400010019000000040000c0180000000400008015000000040000401e0000000400000008000000000210000f00000000020840080000000002080015000000000200c003000000000200800d000000000200400b0000000002000007000000000020001a0000000000188011000000000018400e0000000000180007000000000010c00a000000000010801c0000000000104008000000000010001500000000000940140000000000090019000000000008c01600000000000880120000000000084007000000000008000e000000000001800c000000000001400d0000000000010015000000000000c015000000000000801800000000000040020000000000000009)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_au10r (face mode_au10r 9) x (unpackSPoly 88 0x21000000800090002100000004014000210000000000e000200800000401b0002008000000006000200080000001c000200040000801900020004000040120002000400000004000200000200001e000200000010401e0002000000100002000200000008801c0002000000084016000200000008000e000200000001001e000200000000c017000200000000801a000200000000400a0002000000000007000020000100001e0000100401000019000010000108401d000010000108000400001000010080030000100001004003000000840100001d000000800100801d0000008001004006000000800100001600000008010040190000000801000010000000040110000e0000000401084019000000040108000c000000040100c012000000040100801600000004010040180000000401000003000000000308001700000000030040140000000003000014000000000118000d0000000001108006000000000110400e000000000110000c000000000108c002000000000108800f000000000108401000000000010800120000000001014014000000000101001a000000000100c0050000000001008012000000000100400a000000000100001a)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_au10r (face mode_au10r 10) x (unpackSPoly 88 0x4000001000014000210040000001b00021000000800040002100000008006000210000000400e000210000000000600020080000800090002008000004014000200800000000e00020008000000160002000400084019000200040008000c00020004000080090002000400004009000200000200401e000200000200001e000200000018001700020000001040020002000000100018000200000008c00f000200000008800f0002000000084016000200000008001d0002000000010003000200000000c01e000200000000801c00020000000040080002000000000013000020000100001e000010800100000900001004010040190000100401000019000010000110000700001000010840020000100001080002000010000100c00f000010000100801a000010000100401600001000010000120000008401000019000000800108401d000000800108000400000080010080030000008001004003000000080100400d000000080100000d000000040110000b00000004010880190000000401084006000000040108000c000000040100c01300000004010080150000000401004013000000040100001c0000000003080007000000000300800a0000000003004014000000000300000a000000000118401e000000000118000a000000000110801e0000000001104016000000000110000a0000000001090018000000000108c00c000000000108800e000000000108401100000000010800190000000001014014000000000101001d000000000100c0160000000001008007000000000100400f0000000001000007)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys007_reflection_balanced_complete_au10r_unit_ideal

theorem reject_au10r {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c7 : y 7=1) (ne : y 10≠0)
    (hz : ∀ j,evalTerms (face mode_au10r j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 9 then (![y 2,y 3,y 4,y 5,y 6,y 8,y 9,y 10,(y 10)⁻¹] : Fin 9 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_au10r := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c7
    · rfl
    · rfl
    · rfl
  rw [he] at hz
  exact consume_au10r x (show (y 10)⁻¹*y 10=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_au10r

def mode_au11g : Mode := ⟨false,false,true,true⟩
def slot_au11g : Fin 11 → Fin (8+2) := ![1,0,2,3,4,5,6,1,1,7,8]

theorem consume_au11g {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 7*x 2=1)
    (hz : ∀ j,evalTerms (face mode_au11g j) (chartVal x ∘ slot_au11g)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=14) TransferCerts.sys008_reflection_balanced_complete_au11g_orig x
  · intro raw hr
    simp only [TransferCerts.sys008_reflection_balanced_complete_au11g_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_au11g (face mode_au11g 0) x (unpackSPoly 14 0x108000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_au11g (face mode_au11g 1) x (unpackSPoly 14 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_au11g (face mode_au11g 2) x (unpackSPoly 14 0x1000001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_au11g (face mode_au11g 3) x (unpackSPoly 14 0x1000003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_au11g (face mode_au11g 5) x (unpackSPoly 14 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_au11g (face mode_au11g 6) x (unpackSPoly 14 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_au11g (face mode_au11g 7) x (unpackSPoly 14 0x10000000001b0000000001080014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_au11g (face mode_au11g 8) x (unpackSPoly 14 0x800000401b000000800000001d000000040008001d000000000200000a0000000000100015000000000008801d00000000000840060000000000080016000000000000c009000000000000801800000000000040130000000000000018)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_au11g (face mode_au11g 9) x (unpackSPoly 14 0x10000000401b0000100000000006000000040100001d000000000100801d00000000010040060000000001000016)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_au11g (face mode_au11g 10) x (unpackSPoly 14 0x1000000800090000100000004014000010000000000e00000080010000090000000401000019000000000108401d000000000108000400000000010080030000000001004003)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys008_reflection_balanced_complete_au11g_unit_ideal

theorem reject_au11g {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c7 : y 7=1) (c8 : y 8=1) (ne : y 4≠0)
    (hz : ∀ j,evalTerms (face mode_au11g j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 8 then (![y 2,y 3,y 4,y 5,y 6,y 9,y 10,(y 4)⁻¹] : Fin 8 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_au11g := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c7
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_au11g x (show (y 4)⁻¹*y 4=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_au11g

def mode_au11r : Mode := ⟨false,false,true,true⟩
def slot_au11r : Fin 11 → Fin (8+2) := ![1,0,2,3,4,5,6,1,1,7,8]

theorem consume_au11r {K : Type*} [Field K] [CharP K 31] (x : ℕ → K) (hi : x 7*x 6=1)
    (hz : ∀ j,evalTerms (face mode_au11r j) (chartVal x ∘ slot_au11r)=0) : False := by
  let : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  apply rawIdeal_unit_no_solution (p:=31) (n:=8) (uFuel:=14) TransferCerts.sys009_reflection_balanced_complete_au11r_orig x
  · intro raw hr
    simp only [TransferCerts.sys009_reflection_balanced_complete_au11r_orig,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed_archive_zero slot_au11r (face mode_au11r 0) x (unpackSPoly 14 0x108000b)
        (by decide +kernel) (by decide +kernel) (hz 0)
    · exact packed_archive_zero slot_au11r (face mode_au11r 1) x (unpackSPoly 14 0x80001)
        (by decide +kernel) (by decide +kernel) (hz 1)
    · exact packed_archive_zero slot_au11r (face mode_au11r 2) x (unpackSPoly 14 0x1000001)
        (by decide +kernel) (by decide +kernel) (hz 2)
    · exact packed_archive_zero slot_au11r (face mode_au11r 3) x (unpackSPoly 14 0x1000003)
        (by decide +kernel) (by decide +kernel) (hz 3)
    · exact packed_archive_zero slot_au11r (face mode_au11r 5) x (unpackSPoly 14 0x8000000002)
        (by decide +kernel) (by decide +kernel) (hz 5)
    · exact packed_archive_zero slot_au11r (face mode_au11r 6) x (unpackSPoly 14 0x100000000002)
        (by decide +kernel) (by decide +kernel) (hz 6)
    · exact packed_archive_zero slot_au11r (face mode_au11r 7) x (unpackSPoly 14 0x10000000001b0000000001080014)
        (by decide +kernel) (by decide +kernel) (hz 7)
    · exact packed_archive_zero slot_au11r (face mode_au11r 8) x (unpackSPoly 14 0x800000401b000000800000001d000000040008001d000000000200000a0000000000100015000000000008801d00000000000840060000000000080016000000000000c009000000000000801800000000000040130000000000000018)
        (by decide +kernel) (by decide +kernel) (hz 8)
    · exact packed_archive_zero slot_au11r (face mode_au11r 9) x (unpackSPoly 14 0x10000000401b0000100000000006000000040100001d000000000100801d00000000010040060000000001000016)
        (by decide +kernel) (by decide +kernel) (hz 9)
    · exact packed_archive_zero slot_au11r (face mode_au11r 10) x (unpackSPoly 14 0x1000000800090000100000004014000010000000000e00000080010000090000000401000019000000000108401d000000000108000400000000010080030000000001004003)
        (by decide +kernel) (by decide +kernel) (hz 10)
    · have hp : (31:K)=0 := CharP.cast_eq_zero K 31
      norm_num [unpackSPoly,strictPair,evalSPoly,evalMKey]
      linear_combination hi + hp
  · exact TransferCerts.sys009_reflection_balanced_complete_au11r_unit_ideal

theorem reject_au11r {K : Type*} [Field K] [CharP K 31] (y : Fin 11 → K)
    (c0 : y 0=1) (c1 : y 1=0) (c7 : y 7=1) (c8 : y 8=1) (ne : y 10≠0)
    (hz : ∀ j,evalTerms (face mode_au11r j) y=0) : False := by
  let x : ℕ → K := fun i => if h : i < 8 then (![y 2,y 3,y 4,y 5,y 6,y 9,y 10,(y 10)⁻¹] : Fin 8 → K) ⟨i,h⟩ else 0
  have he : y=chartVal x ∘ slot_au11r := by
    funext i
    fin_cases i
    · exact c0
    · exact c1
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact c7
    · exact c8
    · rfl
    · rfl
  rw [he] at hz
  exact consume_au11r x (show (y 10)⁻¹*y 10=1 from inv_mul_cancel₀ ne) hz

#print axioms reject_au11r

end
end MultiplicationBudget.BReflection.Balanced
