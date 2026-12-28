module
public import NineFamily
public import OrderedB.Center
public import OrderedB.Dominance
public import AffineB.Change

/-! Recover the original ordered tuple from the scaled affine coordinates. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

def realize (x : Vec) : Slots ℝ :=
  let p := AffineB.inverse (AffineB.decode x)
  assemble p.1 p.2.1 p.2.2

def readBack (g : Slots ℝ) : Vec :=
  AffineB.encode (AffineB.forward (OrderedB.unpack g,g 10,g 9))

lemma read_prefix (p : AffineB.Params ℝ) :
    OrderedB.unpack (assemble p.1 p.2.1 p.2.2) = p.1 := by
  funext i
  fin_cases i <;> rfl

lemma recover (x : Vec) (h : AffineB.h x ≠ 0) :
    readBack (realize x) = x ∧ raw (realize x) = AffineB.F x := by
  rw [AffineB.h_eq] at h
  constructor
  · unfold readBack realize
    dsimp only
    rw [read_prefix]
    change AffineB.encode (AffineB.forward (AffineB.inverse (AffineB.decode x))) = x
    rw [AffineB.forward_inverse _ h,AffineB.encode_decode]
  unfold realize
  dsimp only
  rw [centered_raw,AffineB.inverse_value _ h,AffineB.F_eq]

theorem scaled_program {s : ℝ} {x y : Vec}
    (hs : s ≠ 0) (hx : delta x ≠ 0) (val : family s x = y) :
    readBack (realize (input s x)) = input s x ∧
    raw (realize (input s x)) = curve s y := by
  have ne : AffineB.h (input s x) ≠ 0 := by
    rw [rescaled_guard]
    exact mul_ne_zero (pow_ne_zero _ hs) hx
  exact ⟨(recover _ ne).1,(recover _ ne).2.trans (by rw [scaled_value,val])⟩

theorem fourth_slot (s : ℝ) (x : Vec) : input s x 3 = x 3 := by
  change s^0*x 3 = x 3
  rw [pow_zero,one_mul]

#print axioms recover
#print axioms scaled_program
#print axioms fourth_slot
end
end MultiplicationBudget.Nine
