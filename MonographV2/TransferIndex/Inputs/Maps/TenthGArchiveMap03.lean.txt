import BReflection.NinthPackedChart
import BReflection.TenthGChart
namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (evalTerms chartVal digitCheck packedRow packedRow_eval digitCheck_sound packed_archive_zero)
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
def mode_a174 : Mode := ⟨true,false⟩
def slot_a174 : Fin 10→Fin (5+2) := ![0,2,1,1,3,5,0,6,4,0]
def orig_a174 : List ℕ := [0x108001e0000000000000015,0x10000020000000000000008,0x401000002000000002000000a000000000100c004000000000000800a0000000000000001,0x400000002000000004000001e000000002000801d0000000000010017000000000000c004,0x2100001d000000000100801d000000000100401b0000000000004011000000000000000a,0x40100401b000000040000000a000000004100001c0000000021008019000000002000401d000000002000001d000000000101001e000000000000c003000000000000801d000000000000401d,0x42000001d000000040000801d000000040000401b0000000040004019000000004000001c000000002000c01200000000200080190000000000014014000000000001001e,0x4010000090000000021004019000000002100001b000000000100c00f0000000001008006000000000000800a000000000000401e0000000000000014]
theorem kills_a174 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a174 j) (chartVal x ∘ slot_a174)=0) :
    ∀ raw∈orig_a174,evalSPoly 5 x (unpackSPoly 512 raw)=0 := by
  intro raw hr
  simp only [orig_a174,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed_archive_zero slot_a174 (chartTerms mode_a174 0) x (unpackSPoly 512 0x108001e0000000000000015) (by decide +kernel) (by decide +kernel) (hz 0)
  · exact packed_archive_zero slot_a174 (chartTerms mode_a174 2) x (unpackSPoly 512 0x10000020000000000000008) (by decide +kernel) (by decide +kernel) (hz 2)
  · exact packed_archive_zero slot_a174 (chartTerms mode_a174 3) x (unpackSPoly 512 0x401000002000000002000000a000000000100c004000000000000800a0000000000000001) (by decide +kernel) (by decide +kernel) (hz 3)
  · exact packed_archive_zero slot_a174 (chartTerms mode_a174 4) x (unpackSPoly 512 0x400000002000000004000001e000000002000801d0000000000010017000000000000c004) (by decide +kernel) (by decide +kernel) (hz 4)
  · exact packed_archive_zero slot_a174 (chartTerms mode_a174 5) x (unpackSPoly 512 0x2100001d000000000100801d000000000100401b0000000000004011000000000000000a) (by decide +kernel) (by decide +kernel) (hz 5)
  · exact packed_archive_zero slot_a174 (chartTerms mode_a174 6) x (unpackSPoly 512 0x40100401b000000040000000a000000004100001c0000000021008019000000002000401d000000002000001d000000000101001e000000000000c003000000000000801d000000000000401d) (by decide +kernel) (by decide +kernel) (hz 6)
  · exact packed_archive_zero slot_a174 (chartTerms mode_a174 7) x (unpackSPoly 512 0x42000001d000000040000801d000000040000401b0000000040004019000000004000001c000000002000c01200000000200080190000000000014014000000000001001e) (by decide +kernel) (by decide +kernel) (hz 7)
  · exact packed_archive_zero slot_a174 (chartTerms mode_a174 8) x (unpackSPoly 512 0x4010000090000000021004019000000002100001b000000000100c00f0000000001008006000000000000800a000000000000401e0000000000000014) (by decide +kernel) (by decide +kernel) (hz 8)
#print axioms kills_a174

def mode_a175 : Mode := ⟨true,false⟩
def slot_a175 : Fin 10→Fin (5+2) := ![0,2,1,4,3,1,0,6,5,0]
def orig_a175 : List ℕ := [0x2008001e0000000000000015,0x210000020000000000000008,0x420000002000000002000c0040000000002000001000000000000800a000000000000000a,0x401000002000000000100c0040000000000010017000000000000801d000000000000001e,0x2100401b000000002000801d000000002000001d000000000100000a0000000000004011,0x42000401b000000040000000a000000002001001e0000000020008019000000002000001c000000000200401d000000000100801d000000000100001d000000000000c003000000000000401d,0x40100401b000000040000801d000000040000001d000000000101001e0000000001008019000000000100001c0000000000014014000000000000c0120000000000004019,0x4200000090000000021008006000000002100001b000000002000c00f00000000200040190000000002000014000000000100401e000000000000800a]
theorem kills_a175 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a175 j) (chartVal x ∘ slot_a175)=0) :
    ∀ raw∈orig_a175,evalSPoly 5 x (unpackSPoly 512 raw)=0 := by
  intro raw hr
  simp only [orig_a175,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed_archive_zero slot_a175 (chartTerms mode_a175 0) x (unpackSPoly 512 0x2008001e0000000000000015) (by decide +kernel) (by decide +kernel) (hz 0)
  · exact packed_archive_zero slot_a175 (chartTerms mode_a175 2) x (unpackSPoly 512 0x210000020000000000000008) (by decide +kernel) (by decide +kernel) (hz 2)
  · exact packed_archive_zero slot_a175 (chartTerms mode_a175 3) x (unpackSPoly 512 0x420000002000000002000c0040000000002000001000000000000800a000000000000000a) (by decide +kernel) (by decide +kernel) (hz 3)
  · exact packed_archive_zero slot_a175 (chartTerms mode_a175 4) x (unpackSPoly 512 0x401000002000000000100c0040000000000010017000000000000801d000000000000001e) (by decide +kernel) (by decide +kernel) (hz 4)
  · exact packed_archive_zero slot_a175 (chartTerms mode_a175 5) x (unpackSPoly 512 0x2100401b000000002000801d000000002000001d000000000100000a0000000000004011) (by decide +kernel) (by decide +kernel) (hz 5)
  · exact packed_archive_zero slot_a175 (chartTerms mode_a175 6) x (unpackSPoly 512 0x42000401b000000040000000a000000002001001e0000000020008019000000002000001c000000000200401d000000000100801d000000000100001d000000000000c003000000000000401d) (by decide +kernel) (by decide +kernel) (hz 6)
  · exact packed_archive_zero slot_a175 (chartTerms mode_a175 7) x (unpackSPoly 512 0x40100401b000000040000801d000000040000001d000000000101001e0000000001008019000000000100001c0000000000014014000000000000c0120000000000004019) (by decide +kernel) (by decide +kernel) (hz 7)
  · exact packed_archive_zero slot_a175 (chartTerms mode_a175 8) x (unpackSPoly 512 0x4200000090000000021008006000000002100001b000000002000c00f00000000200040190000000002000014000000000100401e000000000000800a) (by decide +kernel) (by decide +kernel) (hz 8)
#print axioms kills_a175

def mode_a176 : Mode := ⟨true,true⟩
def slot_a176 : Fin 10→Fin (4+2) := ![0,2,1,4,3,1,0,0,5,0]
def orig_a176 : List ℕ := [0x2008001e0000000000000015,0x210000020000000000000008,0x20000002,0x1000002,0x2000401b000000000000000a,0x100401b000000000000801d000000000000001d,0x20000009]
theorem kills_a176 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a176 j) (chartVal x ∘ slot_a176)=0) :
    ∀ raw∈orig_a176,evalSPoly 4 x (unpackSPoly 512 raw)=0 := by
  intro raw hr
  simp only [orig_a176,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed_archive_zero slot_a176 (chartTerms mode_a176 0) x (unpackSPoly 512 0x2008001e0000000000000015) (by decide +kernel) (by decide +kernel) (hz 0)
  · exact packed_archive_zero slot_a176 (chartTerms mode_a176 2) x (unpackSPoly 512 0x210000020000000000000008) (by decide +kernel) (by decide +kernel) (hz 2)
  · exact packed_archive_zero slot_a176 (chartTerms mode_a176 3) x (unpackSPoly 512 0x20000002) (by decide +kernel) (by decide +kernel) (hz 3)
  · exact packed_archive_zero slot_a176 (chartTerms mode_a176 4) x (unpackSPoly 512 0x1000002) (by decide +kernel) (by decide +kernel) (hz 4)
  · exact packed_archive_zero slot_a176 (chartTerms mode_a176 6) x (unpackSPoly 512 0x2000401b000000000000000a) (by decide +kernel) (by decide +kernel) (hz 6)
  · exact packed_archive_zero slot_a176 (chartTerms mode_a176 7) x (unpackSPoly 512 0x100401b000000000000801d000000000000001d) (by decide +kernel) (by decide +kernel) (hz 7)
  · exact packed_archive_zero slot_a176 (chartTerms mode_a176 8) x (unpackSPoly 512 0x20000009) (by decide +kernel) (by decide +kernel) (hz 8)
#print axioms kills_a176

def mode_a165 : Mode := ⟨false,false⟩
def slot_a165 : Fin 10→Fin (5+2) := ![0,2,0,4,3,5,0,6,1,0]
def orig_a165 : List ℕ := [0x8001e,0x1000002,0x400000002000000000000c004,0x401000002000000004000001e000000002000801d000000000100c0040000000000010017,0x2000001d000000000100401b000000000000801d,0x40000401b000000004000001c0000000020008019000000000001001e,0x42000001d000000040100401b000000040000801d000000004100001c00000000400040190000000021008019000000002000c012000000000101001e0000000000014014000000000000001e,0x400000009000000002100001b00000000200040190000000001008006000000000000c00f]
theorem kills_a165 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a165 j) (chartVal x ∘ slot_a165)=0) :
    ∀ raw∈orig_a165,evalSPoly 5 x (unpackSPoly 512 raw)=0 := by
  intro raw hr
  simp only [orig_a165,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed_archive_zero slot_a165 (chartTerms mode_a165 0) x (unpackSPoly 512 0x8001e) (by decide +kernel) (by decide +kernel) (hz 0)
  · exact packed_archive_zero slot_a165 (chartTerms mode_a165 2) x (unpackSPoly 512 0x1000002) (by decide +kernel) (by decide +kernel) (hz 2)
  · exact packed_archive_zero slot_a165 (chartTerms mode_a165 3) x (unpackSPoly 512 0x400000002000000000000c004) (by decide +kernel) (by decide +kernel) (hz 3)
  · exact packed_archive_zero slot_a165 (chartTerms mode_a165 4) x (unpackSPoly 512 0x401000002000000004000001e000000002000801d000000000100c0040000000000010017) (by decide +kernel) (by decide +kernel) (hz 4)
  · exact packed_archive_zero slot_a165 (chartTerms mode_a165 5) x (unpackSPoly 512 0x2000001d000000000100401b000000000000801d) (by decide +kernel) (by decide +kernel) (hz 5)
  · exact packed_archive_zero slot_a165 (chartTerms mode_a165 6) x (unpackSPoly 512 0x40000401b000000004000001c0000000020008019000000000001001e) (by decide +kernel) (by decide +kernel) (hz 6)
  · exact packed_archive_zero slot_a165 (chartTerms mode_a165 7) x (unpackSPoly 512 0x42000001d000000040100401b000000040000801d000000004100001c00000000400040190000000021008019000000002000c012000000000101001e0000000000014014000000000000001e) (by decide +kernel) (by decide +kernel) (hz 7)
  · exact packed_archive_zero slot_a165 (chartTerms mode_a165 8) x (unpackSPoly 512 0x400000009000000002100001b00000000200040190000000001008006000000000000c00f) (by decide +kernel) (by decide +kernel) (hz 8)
#print axioms kills_a165

def mode_a166 : Mode := ⟨true,false⟩
def slot_a166 : Fin 10→Fin (4+2) := ![0,1,0,3,2,4,0,5,1,0]
def orig_a166 : List ℕ := [0x401e,0x80002,0x200000020000000000000004,0x20080002000000000200001e000000000100001d00000000000800040000000000000017,0x100001d000000000008001b000000000000001d,0x2000001b000000000200001c0000000001000019000000000000001e,0x2100001d000000002008001b000000002000001d000000000208001c000000000200001900000000010800190000000001000012000000000008001e0000000000000014,0x20000009000000000108001b00000000010000190000000000080006000000000000000f]
theorem kills_a166 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a166 j) (chartVal x ∘ slot_a166)=0) :
    ∀ raw∈orig_a166,evalSPoly 4 x (unpackSPoly 512 raw)=0 := by
  intro raw hr
  simp only [orig_a166,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed_archive_zero slot_a166 (chartTerms mode_a166 0) x (unpackSPoly 512 0x401e) (by decide +kernel) (by decide +kernel) (hz 0)
  · exact packed_archive_zero slot_a166 (chartTerms mode_a166 2) x (unpackSPoly 512 0x80002) (by decide +kernel) (by decide +kernel) (hz 2)
  · exact packed_archive_zero slot_a166 (chartTerms mode_a166 3) x (unpackSPoly 512 0x200000020000000000000004) (by decide +kernel) (by decide +kernel) (hz 3)
  · exact packed_archive_zero slot_a166 (chartTerms mode_a166 4) x (unpackSPoly 512 0x20080002000000000200001e000000000100001d00000000000800040000000000000017) (by decide +kernel) (by decide +kernel) (hz 4)
  · exact packed_archive_zero slot_a166 (chartTerms mode_a166 5) x (unpackSPoly 512 0x100001d000000000008001b000000000000001d) (by decide +kernel) (by decide +kernel) (hz 5)
  · exact packed_archive_zero slot_a166 (chartTerms mode_a166 6) x (unpackSPoly 512 0x2000001b000000000200001c0000000001000019000000000000001e) (by decide +kernel) (by decide +kernel) (hz 6)
  · exact packed_archive_zero slot_a166 (chartTerms mode_a166 7) x (unpackSPoly 512 0x2100001d000000002008001b000000002000001d000000000208001c000000000200001900000000010800190000000001000012000000000008001e0000000000000014) (by decide +kernel) (by decide +kernel) (hz 7)
  · exact packed_archive_zero slot_a166 (chartTerms mode_a166 8) x (unpackSPoly 512 0x20000009000000000108001b00000000010000190000000000080006000000000000000f) (by decide +kernel) (by decide +kernel) (hz 8)
#print axioms kills_a166

def mode_a167 : Mode := ⟨true,false⟩
def slot_a167 : Fin 10→Fin (4+2) := ![0,2,0,4,3,1,0,5,1,0]
def orig_a167 : List ℕ := [0x8001e,0x1000002,0x20000002000000000000c004,0x21000002000000000100c0040000000000010017000000000000801d000000000000001e,0x100401b000000000000801d000000000000001d,0x2000401b000000000001001e0000000000008019000000000000001c,0x2100401b000000002000801d000000002000001d000000000101001e0000000001008019000000000100001c0000000000014014000000000000c0120000000000004019,0x200000090000000001008006000000000100001b000000000000c00f0000000000004019]
theorem kills_a167 {K : Type*} [Field K] [CharP K 31] (x : ℕ→K)
    (hz : ∀ j,evalTerms (chartTerms mode_a167 j) (chartVal x ∘ slot_a167)=0) :
    ∀ raw∈orig_a167,evalSPoly 4 x (unpackSPoly 512 raw)=0 := by
  intro raw hr
  simp only [orig_a167,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact packed_archive_zero slot_a167 (chartTerms mode_a167 0) x (unpackSPoly 512 0x8001e) (by decide +kernel) (by decide +kernel) (hz 0)
  · exact packed_archive_zero slot_a167 (chartTerms mode_a167 2) x (unpackSPoly 512 0x1000002) (by decide +kernel) (by decide +kernel) (hz 2)
  · exact packed_archive_zero slot_a167 (chartTerms mode_a167 3) x (unpackSPoly 512 0x20000002000000000000c004) (by decide +kernel) (by decide +kernel) (hz 3)
  · exact packed_archive_zero slot_a167 (chartTerms mode_a167 4) x (unpackSPoly 512 0x21000002000000000100c0040000000000010017000000000000801d000000000000001e) (by decide +kernel) (by decide +kernel) (hz 4)
  · exact packed_archive_zero slot_a167 (chartTerms mode_a167 5) x (unpackSPoly 512 0x100401b000000000000801d000000000000001d) (by decide +kernel) (by decide +kernel) (hz 5)
  · exact packed_archive_zero slot_a167 (chartTerms mode_a167 6) x (unpackSPoly 512 0x2000401b000000000001001e0000000000008019000000000000001c) (by decide +kernel) (by decide +kernel) (hz 6)
  · exact packed_archive_zero slot_a167 (chartTerms mode_a167 7) x (unpackSPoly 512 0x2100401b000000002000801d000000002000001d000000000101001e0000000001008019000000000100001c0000000000014014000000000000c0120000000000004019) (by decide +kernel) (by decide +kernel) (hz 7)
  · exact packed_archive_zero slot_a167 (chartTerms mode_a167 8) x (unpackSPoly 512 0x200000090000000001008006000000000100001b000000000000c00f0000000000004019) (by decide +kernel) (by decide +kernel) (hz 8)
#print axioms kills_a167
end
end MultiplicationBudget.BReflection.TenthG
