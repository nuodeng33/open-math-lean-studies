module

public import TaperedConstruction.Through

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

namespace Rows

/-- Number of still-active chains at level t. -/
def mass (t : ℕ) : List Row → ℕ
  | [] => 0
  | u :: l => (if t ≤ u.depth then u.count else 0) + mass t l

theorem mass_antitone (l : List Row) : Antitone (fun t => mass t l) := by
  intro i j hij
  change mass j l ≤ mass i l
  induction l with
  | nil => exact le_rfl
  | cons u l ih =>
    rw [mass,mass]
    exact Nat.add_le_add (by split_ifs <;> omega) ih

def height (t : ℕ) : List Row → ℕ
  | [] => 0
  | u :: l => u.count * (min t u.depth + 1) + height t l

theorem height_zero (l : List Row) : height 0 l = mass 0 l := by
  induction l with
  | nil => rfl
  | cons u l ih => simp [height,mass,ih]

theorem height_step (t : ℕ) (l : List Row) :
    height (t+1) l = height t l + mass (t+1) l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [height,height,mass,ih]
    split
    next h =>
      rw [min_eq_left h,min_eq_left (by omega : t ≤ u.depth),Nat.mul_succ]
      omega
    next h =>
      rw [min_eq_right (by omega : u.depth ≤ t+1),min_eq_right (by omega : u.depth ≤ t)]
      omega

def partialLength (p : Widths) (t : ℕ) : List Row → ℕ
  | [] => 0
  | u :: l =>
    u.count * (p.L (min t u.depth) + p.N (min t u.depth)) + partialLength p t l

variable {p : Widths} {l : List Row} {s : ℕ}

theorem partial_full (h : ∀ u ∈ l, u.depth ≤ s) : partialLength p s l = length p l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [partialLength,length,min_eq_right (h u List.mem_cons_self),Row.length,Row.stride]
    rw [ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

theorem partial_zero (p : Widths) (l : List Row) :
    partialLength p 0 l = mass 0 l * (p.w 0 + p.w 0) := by
  induction l with
  | nil => simp [partialLength,mass]
  | cons u l ih => simp [partialLength,mass,Widths.L,Widths.N,ih,add_mul]

theorem partial_step (p : Widths) (t : ℕ) (l : List Row) :
    partialLength p (t+1) l = partialLength p t l + mass (t+1) l * (2*p.N (t+1)) := by
  induction l with
  | nil => simp [partialLength,mass]
  | cons u l ih =>
    rw [partialLength,partialLength,mass,ih]
    split
    next h =>
      rw [min_eq_left h,min_eq_left (by omega : t ≤ u.depth),Widths.L,Widths.step,e,Widths.N]
      ring
    next h =>
      rw [min_eq_right (by omega : u.depth ≤ t+1),min_eq_right (by omega : u.depth ≤ t)]
      ring

theorem height_eq (h : ∀ t, p.w t = mass t l) (t : ℕ) : p.N t = height t l := by
  induction t with
  | zero => rw [Widths.N,h,height_zero]
  | succ t ih => rw [Widths.N,h,ih,height_step]

theorem partial_identity (h : ∀ t, p.w t = mass t l) (t : ℕ) :
    partialLength p t l = p.N t ^ 2 + ∑ j ∈ Finset.range (t+1), (p.w j)^2 := by
  induction t with
  | zero =>
    rw [partial_zero,←h,Widths.N,Finset.sum_range_one]
    ring
  | succ t ih =>
    rw [partial_step,ih,←h,Widths.N,Finset.sum_range_succ _ (t+1)]
    ring

theorem length_eq (h : ∀ t, p.w t = mass t l) (hs : ∀ u ∈ l, u.depth ≤ s) :
    length p l = p.N s ^ 2 + ∑ j ∈ Finset.range (s+1), (p.w j)^2 := by
  rw [←partial_full hs]
  exact partial_identity h _

end Rows
end
end MultiplicationBudget.TaperedConstruction
