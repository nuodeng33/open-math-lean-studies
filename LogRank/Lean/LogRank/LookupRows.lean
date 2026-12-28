module

public import LogRank.RowPacking

/-! The column asks for one specified bit of the row. A
single column fiber already contains the separated set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

def lookup (x : Bits r) (j : Fin r) := x j

def rowV (x : Bits r) : Vec r := fun j => Literals.bit (x j)
def colV (j : Fin r) : Vec r := point j

theorem rowV_range (x : Bits r) : unit (rowV x) := by
  intro j
  cases h : x j <;> simp [rowV,Literals.bit,h]

theorem rowV_value (x : Bits r) (j : Fin r) :
    dot (rowV x) (colV j) = bitMatrix lookup x j := by
  cases h : x j <;> simp [dot,rowV,colV,point,Literals.bit,lookup,h]

theorem colV_range (j : Fin r) : colV j ∈ polar rowV := by
  constructor
  · intro i
    unfold colV point
    split <;> norm_num
  intro x
  rw [rowV_value]
  cases h : x j <;> simp [lookup,h]

def spike (j : Fin r) : Bits r := fun i => decide (j=i)

theorem lookup_rank (r : ℕ) : (bitMatrix (lookup (r := r))).rank = r := by
  let M := bitMatrix (lookup (r := r))
  have h : M.submatrix spike id = 1 := by
    ext i j
    simp [M,lookup,spike,Matrix.one_apply]
  have he := M.rank_submatrix_le spike id
  rw [h,Matrix.rank_one,Fintype.card_fin] at he
  exact le_antisymm (M.rank_le_card_width.trans (Fintype.card_fin r).le) he

theorem row_sep (x x' : Bits r) : separation (rowV x) (rowV x') = distN x x' := by
  unfold separation distN
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hx' : x' i <;> norm_num [rowV,hx,hx',Literals.bit]

def extend (b : Bool) (x : Bits n) : Bits (n+1) := Fin.cons b x

theorem extend_pin (b : Bool) (x : Bits n) : lookup (extend b x) 0 = b := by
  simp [lookup,extend]

theorem extend_dist (b : Bool) (x y : Bits n) :
    distN (extend b x) (extend b y) = distN x y := by
  simp [distN,extend,Fin.sum_univ_succ]

theorem extend_inj (b : Bool) : Function.Injective (extend (n := n) b) := by
  intro x y h
  ext i
  simpa [extend] using congrFun h i.succ

end LogRank.Corners
