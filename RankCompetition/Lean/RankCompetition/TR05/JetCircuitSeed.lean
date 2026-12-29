module

public import RankCompetition.TR05.JetCircuitArms
public import RankCompetition.TR05.JetSeparate
public import RankCompetition.TR05.JetFrame

/-!
A polynomial matrix path, with an independent extra simple point when needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

abbrev Seed (A B : Type) := ((A → ℝ[X]) × (B → ℝ[X])) × ((A → ℝ) × (B → ℝ))

def outer (u : A → ℝ) (v : B → ℝ) : Grid A B := fun p => u p.1 * v p.2
def dx (z : Seed A B) (i : ℕ) (a : A) := (z.1.1 a).coeff i
def dy (z : Seed A B) (i : ℕ) (b : B) := (z.1.2 b).coeff i

def line (z : Seed A B) (k : ℕ) : Grid A B :=
  term (fun p : A × B => z.1.1 p.1 * z.1.2 p.2) k
def atom (z : Seed A B) : Grid A B := outer z.2.1 z.2.2
def shift (z : Seed A B) (i j : ℕ) : Grid A B :=
  outer (dx z (i+1)) (dy z j) - outer (dx z i) (dy z (j+1))

theorem convolution (z : Seed A B) (k : ℕ) :
    line z k = ∑ i ∈ range (k+1), outer (dx z i) (dy z (k-i)) := by
  funext ⟨a,b⟩
  simp only [Grid,line,term,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_apply,outer,dx,dy]

def basisPoint (a : A) : A → ℝ := Pi.single a 1

theorem at_cell (a : A) (b : B) : outer (basisPoint a) (basisPoint b) = unitCell a b := by
  funext ⟨i,j⟩
  by_cases hi : i=a <;> by_cases hj : j=b <;> simp [outer,basisPoint,unitCell,hi,hj]

def pin (x : ℕ → A) (s : ℕ) (a : A) := package s (fun i => basisPoint (x i.val) a)

def sample (x : ℕ → A) (y : ℕ → B) (s : ℕ) : Seed A B :=
  ((pin x s,pin y s),(basisPoint (x s),basisPoint (y s)))

variable (x : ℕ → A) (y : ℕ → B)

theorem read_x {i : ℕ} (hi : i < s) : dx (sample x y s) i = basisPoint (x i) :=
  funext fun a => package_coeff s (fun j => basisPoint (x j.val) a) ⟨i,hi⟩

theorem read_y {j : ℕ} (hj : j < s) : dy (sample x y s) j = basisPoint (y j) :=
  funext fun b => package_coeff s (fun i => basisPoint (y i.val) b) ⟨j,hj⟩

theorem read_line {k : ℕ} (hk : k < s) : line (sample x y s) k = diag x y k := by
  rw [convolution,diag]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [read_x _ _ (by omega),read_y _ _ (by omega),at_cell]

theorem read_shift {i j : ℕ} (hi : i+1 < s) (hj : j+1 < s) :
    shift (sample x y s) i j = unitCell (x (i+1)) (y j) - unitCell (x i) (y (j+1)) := by
  rw [shift,read_x _ _ hi,read_y _ _ (by omega),read_x _ _ (by omega),read_y _ _ hj,
    at_cell,at_cell]

theorem read_atom : atom (sample x y s) = unitCell (x s) (y s) := at_cell _ _

end Circuit

end RankCompetition.TR05.Jet
