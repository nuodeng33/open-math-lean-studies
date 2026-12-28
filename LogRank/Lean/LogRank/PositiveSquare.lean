module

public import LogRank.SquareTransfer

/-! A positive family with polynomial ordinary rank.
All rows and all columns have the same average. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

open LogRank.Positive PolygonXC

variable {P : Bits d → X → ℝ} {Q : Bits d → Y → ℝ}

def point [DecidableEq X] (x z : X) : ℝ := if x=z then 1 else 0

theorem point_mass [DecidableEq X] (x : X) : Mass (point x) := by
  refine ⟨by intro i; unfold point; split <;> norm_num,?_⟩
  simp [point]

theorem avg_point [DecidableEq X] (x : X) (g : X → ℝ) : avg (point x) g = g x := by
  simp [avg,point]

theorem pair_point [DecidableEq X] [DecidableEq Y] (F : Matrix X Y ℝ) (x y) :
    pair F (point x) (point y) = F x y := by simp only [pair,avg_point]

open Matrix in
theorem shift_rank (a b u : ℝ) (d : ℕ) :
    (Matrix.of (shifted (d := d) a b u)).rank ≤ (d+1)^2+1 := by
  let l (x : Bits d) (i : Option (Fin d)) := i.elim u (fun j => -(sign (x j)))
  let v (y : Bits d) (i : Option (Fin d)) := i.elim 1 (fun j => sign (y j))
  have hh (x y) : ∑ i, l x i * v y i = u - hits x y := by
    simp [Fintype.sum_option,l,v,hits,sub_eq_add_neg]
  let A : Matrix (Bits d) (Option (Fin d) × Option (Fin d)) ℝ :=
    Matrix.of fun x i => b*l x i.1*l x i.2
  let B : Matrix (Option (Fin d) × Option (Fin d)) (Bits d) ℝ :=
    Matrix.of fun i y => v y i.1*v y i.2
  let C := vecMulVec (fun _ : Bits d => a) (fun _ : Bits d => (1 : ℝ))
  have he : Matrix.of (shifted (d := d) a b u) = A*B+C := by
    ext x y
    rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_prod_type,of_apply,shifted,← hh,sq,mul_sum]
    simp only [A,B,of_apply,C,vecMulVec_apply,mul_one]
    rw [add_comm,mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [he]
  exact (Contexts.add_rank _ _).trans (Nat.add_le_add ((rank_mul_le_left _ _).trans
    (A.rank_le_card_width.trans (by simp [sq]))) (rank_vecMulVec_le _ _))

def weightOf (m : ℕ) : ℝ := 1/(4*(m:ℝ)^2*(1+m)^2)

def exampleTable (m : ℕ) : Matrix (Bits (m^2)) (Bits (m^2)) ℝ :=
  Matrix.of (shifted ((m:ℝ)^2 * weightOf m) (weightOf m) m)

theorem example_rank (m : ℕ) : (exampleTable m).rank ≤ (m^2+1)^2+1 :=
  shift_rank _ _ _ _

theorem example_range (hm : 1 ≤ m) (x y : Bits (m^2)) :
    0 < exampleTable m x y ∧ exampleTable m x y ≤ 1/2 := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (0:ℝ) < m := by linarith
  have hl := abs_sub_le (m:ℝ) 0 (hits x y)
  rw [sub_zero,zero_sub,abs_neg,abs_of_pos hm'] at hl
  have hh := hits_bound x y
  rw [Nat.cast_pow] at hh
  have he : |(m:ℝ)-hits x y| ≤ m*(1+(m:ℝ)) := by linarith
  have hu := sq_le_sq.mpr (he.trans (le_abs_self _))
  have hv := pow_le_pow_left₀ hm'.le (show (m:ℝ) ≤ m*(1+(m:ℝ)) by nlinarith) 2
  simp only [exampleTable,Matrix.of_apply,shifted,weightOf]
  constructor
  · positivity
  field_simp
  nlinarith only [hu,hv]

end LogRank.Saddle
