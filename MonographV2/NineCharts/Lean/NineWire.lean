module
public import AffineB.Centered
public import Mathlib.Tactic

/-! A literal expansion of the ordered, centered B map.
Each term records the power of X, its integer coefficient and the input factors. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 25000

abbrev Ix := Fin 31
abbrev Vec := Ix → ℝ

structure Term where
  degree : ℕ
  scalar : ℤ
  factors : List Ix
  deriving DecidableEq, Repr

def pair (a b : Term) : Term :=
  ⟨a.degree + b.degree, a.scalar * b.scalar, a.factors ++ b.factors⟩

def times (p q : List Term) : List Term :=
  p.flatMap fun a => q.map (pair a)

def value (x : Vec) (a : Term) : ℝ := a.scalar * (a.factors.map x).prod
def atom (x : Vec) (a : Term) : ℝ[X] := C (value x a) * X ^ a.degree
def evalPoly (x : Vec) (p : List Term) : ℝ[X] := (p.map (atom x)).sum

lemma eval_join (x : Vec) (p q : List Term) :
    evalPoly x (p ++ q) = evalPoly x p + evalPoly x q := by
  simp only [evalPoly,List.map_append,List.sum_append]

lemma eval_pair (x : Vec) (a b : Term) :
    atom x (pair a b) = atom x a * atom x b := by
  simp only [atom,value,pair,List.map_append,List.prod_append,Int.cast_mul,map_mul,pow_add]
  ring

lemma eval_row (x : Vec) (a : Term) (q : List Term) :
    evalPoly x (q.map (pair a)) = atom x a * evalPoly x q := by
  induction q with
  | nil => simp [evalPoly]
  | cons b q ih =>
    simp only [List.map_cons,evalPoly,List.sum_cons,eval_pair,mul_add] at *
    rw [ih]

lemma eval_times (x : Vec) (p q : List Term) :
    evalPoly x (times p q) = evalPoly x p * evalPoly x q := by
  induction p with
  | nil => simp [times,evalPoly]
  | cons a p ih =>
    rw [times,List.flatMap_cons,eval_join,eval_row]
    change _ + evalPoly x (times p q) = _
    rw [ih]
    simp [evalPoly,add_mul]

def c8 : List Term :=
  [⟨8,1,[]⟩,
   ⟨6,1,[21]⟩,
   ⟨5,1,[13]⟩,
   ⟨3,1,[29]⟩,
   ⟨1,1,[14]⟩,
   ⟨2,1,[22]⟩,
   ⟨4,1,[1]⟩,
   ⟨0,1,[0]⟩]

def d12 : List Term :=
  [⟨12,1,[]⟩,
   ⟨10,1,[23]⟩,
   ⟨9,1,[15]⟩,
   ⟨8,1,[4]⟩,
   ⟨7,1,[29]⟩,
   ⟨7,1,[21,15]⟩,
   ⟨7,1,[13,23]⟩,
   ⟨7,-2,[21,13]⟩,
   ⟨6,1,[24]⟩,
   ⟨5,1,[16]⟩,
   ⟨3,1,[30]⟩,
   ⟨1,1,[17]⟩,
   ⟨2,1,[25]⟩,
   ⟨4,1,[3]⟩,
   ⟨0,1,[2]⟩]

def u12 : List Term :=
  [⟨1,1,[18]⟩,
   ⟨2,1,[26]⟩,
   ⟨4,1,[7]⟩,
   ⟨0,1,[6]⟩]

def v20 : List Term :=
  [⟨1,1,[19]⟩,
   ⟨2,1,[27]⟩,
   ⟨4,1,[9]⟩,
   ⟨0,1,[8]⟩]

def r32 : List Term :=
  [⟨1,1,[20]⟩,
   ⟨2,1,[28]⟩,
   ⟨4,1,[12]⟩,
   ⟨0,1,[11]⟩]

def wire : List Term :=
  times d12 (times c8 (d12 ++ times [⟨0,1,[5]⟩] c8 ++ u12) ++ v20) ++
  times [⟨0,1,[10]⟩] c8 ++ r32

lemma eval_c8 (x : Vec) :
    evalPoly x c8 = AffineB.octic x := by
  simp [evalPoly,atom,value,c8,AffineB.octic,lin4,lin2]
  ring

lemma eval_d12 (x : Vec) :
    evalPoly x d12 = AffineB.twelfth x := by
  simp [evalPoly,atom,value,d12,AffineB.twelfth,AffineB.seventh,lin4,lin2]
  ring

lemma eval_u12 (x : Vec) :
    evalPoly x u12 = AffineB.adj x := by
  simp [evalPoly,atom,value,u12,AffineB.adj,lin4,lin2]
  ring

lemma eval_v20 (x : Vec) :
    evalPoly x v20 = AffineB.term x := by
  simp [evalPoly,atom,value,v20,AffineB.term,lin4,lin2]
  ring

lemma eval_r32 (x : Vec) :
    evalPoly x r32 = AffineB.residual x := by
  simp [evalPoly,atom,value,r32,AffineB.residual,lin4,lin2]
  ring

lemma eval_scalar (x : Vec) (i : Ix) :
    evalPoly x [⟨0,1,[i]⟩] = C (x i) := by
  simp [evalPoly,atom,value]

theorem original (x : Vec) : evalPoly x wire = AffineB.F x := by
  simp only [wire,eval_join,eval_times,eval_scalar,eval_c8,eval_d12,eval_u12,eval_v20,
    eval_r32,AffineB.F]

#print axioms original
end
end MultiplicationBudget.Nine
