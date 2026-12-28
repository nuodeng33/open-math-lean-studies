module

public import NormalB.Action
public import OrderedB.Slice

/-! Separate the leading term and the translation parameter while retaining all 31 remaining ordered coordinates. -/
@[expose] public section
namespace MultiplicationBudget.NormalB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type}

def unpack (w : Slots K) : Rest K × K × K :=
  (![w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 11,w 12,w 13,w 14,w 15,w 16,w 17,w 18,w 19,w 20,w 21,w 22,w 23,w 24,w 25,w 26,w 27,w 28,w 29,w 30,w 31],w 10,w 9)

variable [Field K]

def encode (p : Rest K × K × K) := assemble p.1 p.2.1 p.2.2

lemma unpack_encode (u : Rest K × K × K) : unpack (encode u) = u := by
  refine Prod.ext ?_ rfl
  funext i;fin_cases i <;> rfl

lemma encode_unpack (w : Slots K) (hg : w 0 = 0) (hc : w 32 = 1) :
    encode (unpack w) = w := by
  funext i
  fin_cases i <;> first | rfl | exact hg.symm | exact hc.symm

lemma encode_value (u : Rest K × K × K) :
    raw (encode u) = Y u.1 u.2.1 u.2.2 := centered_raw ..

variable [CharZero K]

def scale (p : K[X]) := (p.coeff 32)⁻¹
def offset (p : K[X]) := -p.coeff 31 / (32 * p.coeff 32)
def normalized (p : K[X]) := scale p • taylor (offset p) p

lemma change_slots (w : Slots K) (h : (raw w).coeff 32 ≠ 0) :
    let t := action (offset (raw w)) (scale (raw w)) (inv_ne_zero h) w
    t 0 = 0 ∧ t 32 = 1 := by
  simp only [action_g,action_lead,offset,scale,(raw_top w).1,(raw_top w).2]
  have hn : w 32 ≠ 0 := (raw_top w).1 ▸ h
  exact ⟨by field_simp;ring,inv_mul_cancel₀ hn⟩

end
end MultiplicationBudget.NormalB
