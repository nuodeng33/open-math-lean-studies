import EllipticTetrahedron

namespace KSElliptic.TwoKernels
open KSElliptic.Tetrahedron

def columns : List (List Int) :=
  [[1,0,1],[1,0,0],[1,1,0],[0,1,0],[0,1,1],[0,0,1]]

def raw (o : List Nat) : Int :=
  let T := o.map pairs
  let minor (i : Nat) :=
    determinant (((T.zip TwoKernels.columns).filter (fun a => i ∈ a.1)).map Prod.snd)
  sign T.flatten * minor 0 * minor 1 * minor 2 * minor 3

def digits : List Nat := [0,1,2,3,4,5]

def wanted (o : List Nat) : Int :=
  if o.eraseDups.length == 6 then sign o else 0

def test (a b c d e f : Nat) : Bool :=
  let o := [a,b,c,d,e,f]
  let value := raw [b,c,d,e,f,a] - raw o
  value == wanted o

def block (a b : Nat) : Bool :=
  digits.all fun c => digits.all fun d => digits.all fun e => digits.all (test a b c d e)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
theorem b00 : block 0 0 = true := by decide +kernel
theorem b01 : block 0 1 = true := by decide +kernel
theorem b02 : block 0 2 = true := by decide +kernel
theorem b03 : block 0 3 = true := by decide +kernel
theorem b04 : block 0 4 = true := by decide +kernel
theorem b05 : block 0 5 = true := by decide +kernel
theorem b10 : block 1 0 = true := by decide +kernel
theorem b11 : block 1 1 = true := by decide +kernel
theorem b12 : block 1 2 = true := by decide +kernel
theorem b13 : block 1 3 = true := by decide +kernel
theorem b14 : block 1 4 = true := by decide +kernel
theorem b15 : block 1 5 = true := by decide +kernel
theorem b20 : block 2 0 = true := by decide +kernel
theorem b21 : block 2 1 = true := by decide +kernel
theorem b22 : block 2 2 = true := by decide +kernel
theorem b23 : block 2 3 = true := by decide +kernel
theorem b24 : block 2 4 = true := by decide +kernel
theorem b25 : block 2 5 = true := by decide +kernel
theorem b30 : block 3 0 = true := by decide +kernel
theorem b31 : block 3 1 = true := by decide +kernel
theorem b32 : block 3 2 = true := by decide +kernel
theorem b33 : block 3 3 = true := by decide +kernel
theorem b34 : block 3 4 = true := by decide +kernel
theorem b35 : block 3 5 = true := by decide +kernel
theorem b40 : block 4 0 = true := by decide +kernel
theorem b41 : block 4 1 = true := by decide +kernel
theorem b42 : block 4 2 = true := by decide +kernel
theorem b43 : block 4 3 = true := by decide +kernel
theorem b44 : block 4 4 = true := by decide +kernel
theorem b45 : block 4 5 = true := by decide +kernel
theorem b50 : block 5 0 = true := by decide +kernel
theorem b51 : block 5 1 = true := by decide +kernel
theorem b52 : block 5 2 = true := by decide +kernel
theorem b53 : block 5 3 = true := by decide +kernel
theorem b54 : block 5 4 = true := by decide +kernel
theorem b55 : block 5 5 = true := by decide +kernel
theorem full : (digits.all fun a => digits.all (block a)) = true := by
  simp only [digits,List.all_cons,List.all_nil,b00,b01,b02,b03,b04,b05,b10,b11,b12,b13,b14,b15,b20,b21,b22,b23,b24,b25,b30,b31,b32,b33,b34,b35,b40,b41,b42,b43,b44,b45,b50,b51,b52,b53,b54,b55,Bool.and_true]

theorem exact (a b c d e f : Nat) (ha : a ∈ digits) (hb : b ∈ digits)
    (hc : c ∈ digits) (hd : d ∈ digits) (he : e ∈ digits) (hf : f ∈ digits) :
    (raw [b,c,d,e,f,a] - raw [a,b,c,d,e,f])
      = wanted [a,b,c,d,e,f] := by
  have h := full
  simp only [block,List.all_eq_true] at h
  exact eq_of_beq (h a ha b hb c hc d hd e he f hf)

end KSElliptic.TwoKernels