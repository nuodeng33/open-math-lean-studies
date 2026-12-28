module
public import NineWire

/-! The weighted curve from Section 3.1 and its polynomial extension through zero. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

def weights : Fin 8 → ℕ := ![0,3,1,3,1,4,2,2]
def cost (d : ℕ) := weights ⟨d % 8, Nat.mod_lt _ (by decide)⟩
def drops : Ix → ℕ :=
  ![8,4,12,8,4,4,12,8,20,16,24,32,28,3,7,3,7,11,11,19,31,2,6,2,6,10,10,18,30,5,9]

def given : Ix → ℤ :=
  ![23,186,0,0,0,0,-259276012274836892341395,-2041403803620466734099959,
    99,1162,0,0,0,0,-108606468121121486818208,-294095861724238667331749,
    74,546,0,0,0,0,-6674971415839284285603,1,17,49,0,1,0,0,22163920575830356930]

def label : Vec := fun j => given j
def wd (i : Ix) := cost (drops i)
def out (j : Ix) := cost (32 - j.val)
def degreeW (a : Term) := (a.factors.map wd).sum
def input (s : ℝ) (x : Vec) : Vec := fun i => s ^ wd i * x i
def output (s : ℝ) (y : Vec) : Vec := fun i => s ^ out i * y i
def curve (s : ℝ) (y : Vec) := NormalB.target (output s y)
def groupRow (p : List Term) (j : Ix) := p.filter fun a => a.degree == j.val
def powerLeft (a : Term) := degreeW a - cost (32-a.degree)
def flatRow (j : Ix) := (groupRow wire j).filter fun a => powerLeft a == 0
def rowValue (s : ℝ) (x : Vec) (a : Term) := s ^ powerLeft a * value x a
def family (s : ℝ) (x : Vec) : Vec := fun j => ((groupRow wire j).map (rowValue s x)).sum
def initial (x : Vec) : Vec := fun j => ((flatRow j).map (value x)).sum

theorem no_negative_weights :
    wire.all (fun a => decide (cost (32-a.degree) ≤ degreeW a)) = true := by
  decide +kernel

lemma scaling_factors (s : ℝ) (x : Vec) (l : List Ix) :
    (l.map (input s x)).prod = s ^ (l.map wd).sum * (l.map x).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,pow_add]
    unfold input
    ring

lemma weighted_value {a : Term} (ha : a ∈ wire) {j : Ix} (hj : a.degree = j.val)
    (s : ℝ) (x : Vec) : value (input s x) a = s ^ out j * rowValue s x a := by
  have h : cost (32-a.degree) ≤ degreeW a := of_decide_eq_true
    (List.all_eq_true.mp no_negative_weights a ha)
  have e : out j + powerLeft a = degreeW a := by
    unfold out powerLeft
    rw [←hj,Nat.add_sub_of_le h]
  rw [rowValue,←mul_assoc,←pow_add,e]
  simp only [value,scaling_factors,degreeW]
  ring

lemma row_coeff (p : List Term) (j : Ix) (x : Vec) :
    (evalPoly x p).coeff j.val = ((groupRow p j).map (value x)).sum := by
  induction p with
  | nil => simp [evalPoly,groupRow]
  | cons a p ih =>
    change (atom x a + evalPoly x p).coeff j.val = _
    rw [coeff_add,ih]
    by_cases e : a.degree = j.val
    · simp [atom,coeff_X_pow,groupRow,e]
    simp [atom,coeff_X_pow,groupRow,e,Ne.symm e]

theorem scaled_value (s : ℝ) (x : Vec) :
    AffineB.F (input s x) = curve s (family s x) := by
  apply (AffineB.output_iff _ _).2
  funext j
  change (AffineB.F (input s x)).coeff j.val = _
  rw [←original,row_coeff]
  suffices h : ∀ p : List Term, (∀ a ∈ p, a ∈ wire ∧ a.degree = j.val) →
      (p.map (value (input s x))).sum = s ^ out j * (p.map (rowValue s x)).sum by
    apply h
    intro a ha
    obtain ⟨hm,he⟩ := List.mem_filter.mp ha
    exact ⟨hm,beq_iff_eq.mp he⟩
  intro p
  induction p with
  | nil => simp
  | cons a p ih =>
    intro hp
    obtain ⟨hm,he⟩ := hp a List.mem_cons_self
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,weighted_value hm he,
      ih (fun b hb => hp b (List.mem_cons_of_mem a hb)),mul_add]

lemma row_zero (p : List Term) (x : Vec) :
    (p.map (rowValue 0 x)).sum =
      ((p.filter fun a => powerLeft a == 0).map (value x)).sum := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases h : powerLeft a = 0
    · simp [rowValue,h]
    simp [rowValue,h,zero_pow h]

theorem family_zero : family 0 = initial := by
  funext x i
  exact row_zero (groupRow wire i) x

def delta (x : Vec) : ℝ := x 29 + 2*x 23*x 15 - 3*x 21*x 15 - 3*x 13*x 23 + 4*x 21*x 13

theorem rescaled_guard (s : ℝ) (x : Vec) : AffineB.h (input s x) = s^4 * delta x := by
  change s^4*x 29 - s^1*x 21*(s^3*x 15-s^3*x 13) - s^3*x 13*(s^1*x 23-s^1*x 21) +
    2*(s^1*x 23-s^1*x 21)*(s^3*x 15-s^3*x 13) = _
  unfold delta
  ring

#print axioms no_negative_weights
#print axioms scaled_value
#print axioms family_zero
#print axioms rescaled_guard
end
end MultiplicationBudget.Nine
