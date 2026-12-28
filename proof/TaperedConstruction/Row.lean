module

public import TaperedConstruction.Pack

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

/-- Consecutive chains ending at the same depth. Each cell holds C pairs.
There are M cells in the row. -/
structure Row where
  first : ℕ
  depth : ℕ
  M : ℕ
  C : ℕ

namespace Row

def count (u : Row) := u.M * u.C

def stride (u : Row) (p : Widths) := p.L u.depth + p.N u.depth

def length (u : Row) (p : Widths) := u.count * u.stride p

def cost (u : Row) (k : ℕ) := u.count + u.M + u.C*(9*k) + 12*k + 2*u.depth + 3

structure Valid (u : Row) (p : Widths) (s : ℕ) : Prop where
  pos : 0 < u.count
  within : u.first + u.count ≤ p.w 0
  stage : u.depth ≤ s
  last : ∀ j < u.count, p.stop s (u.first+j) = u.depth
  cell : u.C * u.stride p ≤ p.cap u.depth

def segment (u : Row) (p : Widths) (f g : ℕ → ℝ[X]) :=
  block (u.stride p) u.count (fun j => f (u.first+j) + X^(p.L u.depth) * g (u.first+j))

def sectionValue {ι : Type*} (u : Row) (p : Widths) (F G : ℕ → Formal ι) :=
  packed (u.stride p) (p.L u.depth) u.M u.C (fun j => F (u.first+j)) (fun j => G (u.first+j))

variable {ι : Type*} {p : Widths} {s k r : ℕ} {u : Row}
  {V : Bank ι} {F G : ℕ → Formal ι} {d g : Request ι}

theorem Valid.carry (h : u.Valid p s) (hf : p.Carries s V F d)
    (hg : p.freeCarries s V G g) {j : ℕ} (hj : j < u.count) :
    Usable V (p.cap u.depth) (F (u.first+j)) ∧ Usable V (p.cap u.depth) (G (u.first+j)) ∧
    origin (F (u.first+j)) = (p.dataAt u.depth).Y (u.first+j) ∧
    origin (G (u.first+j)) = 0 ∧
    (∀ l, variation l (F (u.first+j)) = d (u.first+j) l) ∧
    ∀ l, variation l (G (u.first+j)) = g (u.first+j) l := by
  have hi : u.first+j < p.w 0 := by have := h.within; omega
  obtain ⟨ha,hb,hc⟩ := hf _ hi
  obtain ⟨hd,he,hh⟩ := hg _ hi
  rw [h.last _ hj] at ha hb hd
  exact ⟨ha,hd,hb,he,hc,hh⟩

theorem Valid.origin (h : u.Valid p s) (hf : p.Carries s V F d)
    (hg : p.freeCarries s V G g) :
    TaperedConstruction.origin (u.sectionValue p F G) =
      p.baseBlock u.depth u.first (u.stride p) u.count := by
  rw [sectionValue,packed_origin,←p.baseBlock_eq,block,block]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨_,_,ha,hb,_⟩ := h.carry hf hg (Finset.mem_range.mp hj)
  rw [ha,hb,mul_zero,add_zero]

theorem Valid.differential (h : u.Valid p s) (hf : p.Carries s V F d)
    (hg : p.freeCarries s V G g) (l : ι) :
    variation l (u.sectionValue p F G) =
      u.segment p (fun i => d i l) (fun i => g i l) := by
  rw [sectionValue,packed_variation,segment,block,block]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨_,_,_,_,ha,hb⟩ := h.carry hf hg (Finset.mem_range.mp hj)
  rw [ha,hb]

theorem Valid.room (h : u.Valid p s) :
    u.first + (u.count*(u.stride p+1) + p.cap u.depth) ≤
      u.length p + (p.cap u.depth+p.cap u.depth) := by
  have hw : p.w 0 ≤ p.cap u.depth :=
    (show p.w 0 ≤ p.cap 0 by rw [Widths.cap,pow_zero];omega).trans (p.cap_mono (Nat.zero_le _))
  rw [length,Nat.mul_add,Nat.mul_one]
  have := h.within
  omega

end Row
end
end MultiplicationBudget.TaperedConstruction
