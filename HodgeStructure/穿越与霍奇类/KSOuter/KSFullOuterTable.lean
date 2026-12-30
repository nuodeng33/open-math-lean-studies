import KSFullOuterAffine

namespace KSOuter
open KSSeed Finset
open scoped Matrix
noncomputable section

abbrev Rows := Endo (Fin 4)
abbrev Vertex := Fin 8

/-- Coordinates are x,w,a,b. The last j rows impose the support condition.
The first 4-2j rows carry the tensor factors. -/
def basis : Vertex → Rows := ![
  !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1],
  !![1,0,-1,-1;0,1,-1,1;1,1,-1,0;1,-1,0,-1],
  !![1,0,0,0;0,0,1,0;0,1,0,0;0,1,0,1],
  !![1,0,0,0;0,0,0,1;0,1,0,0;0,-1,1,0],
  !![0,1,0,0;0,0,1,0;0,0,0,1;1,0,0,-1],
  !![0,1,0,0;0,0,0,1;0,0,1,0;1,0,-1,0],
  !![0,1,0,0;0,0,1,0;0,1,0,1;1,0,-1,0],
  !![0,1,0,0;0,0,0,1;0,-1,1,0;1,0,0,-1]]

def backBasis : Vertex → Rows := ![
  !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1],
  !![-1,0,1,1;0,-1,1,-1;-1,-1,1,0;-1,1,0,1],
  !![1,0,0,0;0,0,1,0;0,1,0,0;0,0,-1,1],
  !![1,0,0,0;0,0,1,0;0,0,1,1;0,1,0,0],
  !![0,0,1,1;1,0,0,0;0,1,0,0;0,0,1,0],
  !![0,0,1,1;1,0,0,0;0,0,1,0;0,1,0,0],
  !![0,1,0,1;1,0,0,0;0,1,0,0;-1,0,1,0],
  !![0,1,0,1;1,0,0,0;1,0,1,0;0,1,0,0]]

def twice : Rows := !![2,0,0,0;0,0,0,2;1,-1,-1,1;1,-1,1,-1]
def rotations : Bool → Rows := fun b => if b then
  !![1,0,1,0;0,1,0,1;-1,0,1,0;0,-1,0,1] else
  !![1,0,0,-1;0,1,1,0;0,-1,1,0;1,0,0,1]

def forward : Bool → Rows := fun b => if b then
  !![1,0,-1,0;0,1,0,1;0,0,-1,1;1,-1,0,0] else
  !![1,0,0,1;-1,0,0,1;0,-1,0,1;1,0,1,0]

def backward : Bool → Rows := fun b => if b then
  !![1,1,-1,1;1,1,-1,-1;-1,1,-1,1;-1,1,1,1] else
  !![1,-1,0,0;1,1,-2,0;-1,1,0,2;1,1,0,0]

theorem multiplied (b : Bool) :
    twice*(rotations b)ᵀ = (2:ℤ) • forward b := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    decide +kernel

set_option maxHeartbeats 2000000 in
theorem squareBasis (s : Vertex) :
    basis s * backBasis s = 1 ∧ backBasis s * basis s = 1 := by
  fin_cases s <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    decide +kernel

theorem squareForward (b : Bool) :
    forward b * backward b = (2:ℤ) • 1 ∧ backward b * forward b = (2:ℤ) • 1 := by
  cases b <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    decide +kernel

def transformed (b : Bool) (s : Vertex) : Frame (Fin 4) where
  rows := basis s * forward b
  reverse := backward b * backBasis s
  n := 2
  hn := by decide
  rp := by
    rw [mul_assoc,←mul_assoc (forward b),(squareForward b).1,smul_mul_assoc,one_mul,
      mul_smul_comm,(squareBasis s).1]
    rfl
  pr := by
    rw [mul_assoc,←mul_assoc (backBasis s),(squareBasis s).2,one_mul,(squareForward b).2]
    rfl

def level : Vertex → ℕ := ![0,0,1,1,1,1,2,2]
abbrev active (s : Vertex) := Fin (4 - 2*level s)

def take (s : Vertex) : active s ↪ Fin 4 where
  toFun i := ⟨i.val,lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩
  inj' := fun _ _ h => Fin.ext (congrArg (fun x : Fin 4 => x.val) h)

def vertex (b : Bool) (s : Vertex) : Shape (active s) (Fin 4) where
  chart := transformed b s
  free i := decide (i.val < 4-level s)
  label := take s
  valid i := by
    apply decide_eq_true
    have h : i.val < 4-2*level s := i.isLt
    change i.val < 4-level s
    omega

theorem rank (s : Vertex) : Fintype.card (Bits (active s)) = 2^(4-2*level s) := by
  simp [Bits,active]

theorem singleFamily (b : Bool) (s : Vertex) : (vertex b s).property :=
  (vertex b s).affineSimple

end
end KSOuter