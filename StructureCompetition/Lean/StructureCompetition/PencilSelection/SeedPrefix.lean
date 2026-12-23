module

public import StructureCompetition.PencilSelection.JetPolynomial

/-!
# The dyadic chart uses the actual four-product space

ONE-DIRECTION.md §1. Use the fixed quartic parameter -1/2. The
old-space coordinates are T, H, X^4, X^2, X and 1 in this order.
The columns of degree at most six are in descending order.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def seedPrefix (z : SeedVector) : Prefix :=
  ⟨-1/2,slot 0 z,slot 1 z,slot 2 z,slot 3 z,slot 4 z,slot 5 z,slot 6 z⟩

def seedU (j : ℕ) (z : SeedVector) : ℝ[X] :=
  C (slot j z)*(seedPrefix z).H+
    (C (slot (j+1) z)*X^4+C (slot (j+2) z)*X^2+C (slot (j+3) z)*X)

def seedV (j : ℕ) (z : SeedVector) : ℝ[X] :=
  C (slot j z)*(seedPrefix z).T+seedU (j+1) z+C (slot (j+5) z)

def seedLow (j : ℕ) (z : SeedVector) : ℝ[X] :=
  C (slot j z)*X^6+C (slot (j+1) z)*X^5+C (slot (j+2) z)*X^4+
    C (slot (j+3) z)*X^3+C (slot (j+4) z)*X^2+C (slot (j+5) z)*X+C (slot (j+6) z)

variable {s : List ℤ}

theorem seedGood.quartic (h : seedGood s) :
    PolyModels (seedPoint s) (jetL (jetParam s)) (fun x => (seedPrefix x).L) := by
  have hp := (models_one (seedPoint s)).singleton.shift
  have hh := PolyModels.cons (models_half _) hp
  rw [jetL]
  convert (PolyModels.cons (h.model 0) hh).shift using 1
  funext x
  simp only [seedPrefix,Prefix.L,PencilSelection.quartic,map_one]
  ring

theorem seedGood.octic (h : seedGood s) :
    PolyModels (seedPoint s) (jetH (jetParam s)) (fun x => (seedPrefix x).H) := by
  have hp := (models_one (seedPoint s)).singleton.shift
  have h₁ := PolyModels.cons (h.model 3) (PolyModels.cons (h.model 2)
    (PolyModels.cons (h.model 1) hp))
  have h₂ := PolyModels.cons (h.model 6) (PolyModels.cons (h.model 5)
    (PolyModels.cons (h.model 4) h₁))
  rw [jetH]
  convert h₂.shift using 1
  funext x
  simp only [seedPrefix,Prefix.H,map_one]
  ring

theorem seedGood.twelve (h : seedGood s) :
    PolyModels (seedPoint s) (jetT (jetParam s)) (fun x => (seedPrefix x).T) :=
  h.octic.product h.quartic

theorem seedGood.upper (h : seedGood s) (j : ℕ) :
    PolyModels (seedPoint s) (jetU (jetParam s) j) (seedU j) := by
  have hp := (h.model (j+1)).singleton.shift
  have hh := PolyModels.cons (h.model (j+3)) (PolyModels.cons (h.model (j+2)) hp)
  rw [jetU]
  convert (h.octic.times (h.model j)).plus hh.shift using 1
  funext x
  unfold seedU
  ring

theorem seedGood.old (h : seedGood s) (j : ℕ) :
    PolyModels (seedPoint s) (jetV (jetParam s) j) (seedV j) :=
  ((h.twelve.times (h.model j)).plus (h.upper (j+1))).plus (h.model (j+5)).singleton

theorem seedGood.small (h : seedGood s) (j : ℕ) :
    PolyModels (seedPoint s) (jetLow (jetParam s) j) (seedLow j) := by
  have h₁ := PolyModels.cons (h.model (j+3)) (PolyModels.cons (h.model (j+2))
    (PolyModels.cons (h.model (j+1)) (h.model j).singleton))
  have h₂ := PolyModels.cons (h.model (j+6)) (PolyModels.cons (h.model (j+5))
    (PolyModels.cons (h.model (j+4)) h₁))
  rw [jetLow]
  convert h₂ using 1
  funext x
  unfold seedLow
  ring

end
end StructureCompetition.PencilSelection
