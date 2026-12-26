module

public import AffineB.Output

/-! A packing of the original centered slots. The two independent free inputs remain in positions ten and nine. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

abbrev Params (K : Type) := Rest K × K × K
abbrev Gates (K : Type) := Source K × TailIn K
abbrev Flags (K : Type) := Prefix K × TailOut K

variable {K : Type}

def toGates (x : Params K) : Gates K :=
  let z := x.1
  let s : Source K := ⟨⟨z 0,z 1,z 2⟩,z 7,z 6,⟨z 3,z 4,z 5,z 21⟩,((z 10,z 11),z 12),
    ((z 18,z 19),z 20),z 17,z 28⟩
  let t : TailIn K := ⟨((x.2.2,x.2.1),z 8),z 9,((z 13,z 14),z 15),z 16,
    ((z 23,z 24),z 25),z 26,z 27,z 22⟩
  (s,t)

def packGates (x : Gates K) : Params K :=
  let s := x.1
  let t := x.2
  (![s.o.a,s.o.b,s.o.c,s.a.x,s.a.y,s.a.z,s.l,s.k,t.e.2,t.g,
      s.j.1.1,s.j.1.2,s.j.2,t.t.1.1,t.t.1.2,t.t.2,t.w,s.c₀,
      s.b.1.1,s.b.1.2,s.b.2,s.a.b,t.c,t.r.1.1,t.r.1.2,t.r.2,t.m,t.n,s.d₀],
    t.e.1.2,t.e.1.1)

lemma gates_left (x : Params K) : packGates (toGates x) = x := by
  refine Prod.ext ?_ rfl
  funext i
  fin_cases i <;> rfl

lemma gates_right (x : Gates K) : toGates (packGates x) = x := rfl

def gates : Params K ≃ Gates K where
  toFun := toGates
  invFun := packGates
  left_inv := gates_left
  right_inv := gates_right

variable [Field K]

lemma value_gates (x : Params K) :
    value (toGates x).1 (toGates x).2 = Y x.1 x.2.1 x.2.2 := by
  rcases x with ⟨z,u,v⟩
  have e : (toGates (z,u,v)).1.Q = tw z := rfl
  have v₀ : octRaw (toGates (z,u,v)).1.o = oct z := rfl
  rw [value,inputE,inputT,oldRead,Source.B,Source.J,e,v₀]
  simp only [Y,last,rightFactor,twenty,J,mix8,addend,OrderedB.low,toGates,
    low_eval,smul_eq_C_mul]
  ring

end
end MultiplicationBudget.AffineB
