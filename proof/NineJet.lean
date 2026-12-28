module
public import NineRows
public import NineIntervalRoot

/-! Integer enclosures of the degree-zero part at each of the nine centres.
The larger ball controls differences even at points on the smaller sphere. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

open _root_.MultiplicationBudget.Nine.Dyadic
abbrev ZVec := Ix → ℤ
abbrev QBox := Ix → I

def realOf (t : ℤ) := (t : ℝ) / (scale : ℝ)
def size : ℤ := 2^286
def inside (r : ℤ) := {x : Vec | ‖x‖ ≤ realOf r}
def unpack (c : ZVec) : Vec := fun j => realOf (c j)
def spread (c : ZVec) (r : ℤ) (j : Ix) : I := ⟨c j-r,c j+r⟩
def unitI (t : ℤ) : I := I.point (t * scale)
def variableJet (c : ZVec) (r : ℤ) (i : Ix) : Jet 31 :=
  ⟨spread c r i, fun j => if j = i then 1 else 0⟩
def coeffJet (a : Term) : Jet 31 := ⟨unitI a.scalar, fun _ => 0⟩
def termJet (c : ZVec) (r : ℤ) (a : Term) : Jet 31 :=
  coeffJet a * ((a.factors.map (variableJet c r)).foldr (·*·) 1)
def totalJet (c : ZVec) (r : ℤ) (p : List Term) : Jet 31 :=
  (p.map (termJet c r)).foldr (·+·) 0
def enclosure (c : ZVec) (j : Ix) := totalJet c (2*size) (rows j)
def centreValue (c : ZVec) (j : Ix) := (totalJet c 0 (rows j)).val
def action (c : ZVec) (x : Vec) := initial (unpack c + x)

lemma unitI_mem (t : ℤ) : (unitI t).Mem (t : ℝ) := by
  change ((t * scale : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((t * scale : ℤ) : ℝ)
  simp [mul_comm]

lemma spread_mem (c : ZVec) (r : ℤ) (i : Ix) (x : Vec) (hx : x ∈ inside r) :
    (spread c r i).Mem ((unpack c + x) i) := by
  have e := (norm_le_pi_norm x i).trans hx
  rw [Real.norm_eq_abs] at e
  have u := (le_div_iff₀ I.scale_pos).mp e
  obtain ⟨hl,hu⟩ := abs_le.mp (show |x i * (scale:ℝ)| ≤ (r:ℝ) by
    rw [abs_mul,abs_of_pos I.scale_pos]
    exact u)
  change ((c i-r:ℤ):ℝ) ≤ (scale:ℝ)*((c i:ℝ)/(scale:ℝ) + x i) ∧
    (scale:ℝ)*((c i:ℝ)/(scale:ℝ) + x i) ≤ ((c i+r:ℤ):ℝ)
  rw [mul_add,mul_div_cancel₀ _ I.scale_pos.ne',mul_comm (scale:ℝ)]
  push_cast
  constructor <;> linarith

lemma factors_cover (c : ZVec) (r : ℤ) (u : List Ix) :
    Covers (inside r) ((u.map (variableJet c r)).foldr (·*·) 1)
      (fun x => (u.map (unpack c + x)).prod) := by
  induction u with
  | nil => exact Covers.one
  | cons i u ih =>
    have a : Covers (inside r) (variableJet c r i) (fun x => (unpack c + x) i) := by
      refine ⟨fun x hx => spread_mem c r i x hx, ?_⟩
      intro x _ y _
      refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
      · intro j
        by_cases e : j = i
        · simpa only [variableJet,e,ite_true] using I.mem_one
        · simpa only [variableJet,ite_eq_right e] using I.mem_zero
      simp [ite_mul]
    exact a.mul ih

lemma total_cover (c : ZVec) (r : ℤ) (p : List Term) :
    Covers (inside r) (totalJet c r p) (fun x => (p.map (value (unpack c + x))).sum) := by
  induction p with
  | nil => exact Covers.zero
  | cons a p ih =>
    have hc : Covers (inside r) (coeffJet a) (fun _ => (a.scalar:ℝ)) := Covers.const (unitI_mem _)
    exact (hc.mul (factors_cover c r a.factors)).add ih

lemma action_cover (c : ZVec) (j : Ix) :
    Covers (inside (2*size)) (enclosure c j) (fun x => action c x j) := by
  simp only [action,initial_form]
  exact total_cover _ _ _

lemma centre_mem (c : ZVec) (j : Ix) : (centreValue c j).Mem (action c 0 j) := by
  rw [action,initial_form]
  exact (total_cover c 0 (rows j)).value 0 (by simp [inside,realOf])

#print axioms action_cover
#print axioms centre_mem
end
end MultiplicationBudget.Nine
