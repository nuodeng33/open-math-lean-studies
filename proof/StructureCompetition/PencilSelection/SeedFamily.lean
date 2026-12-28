module

public import StructureCompetition.PencilSelection.SeedPrefix

/-!
# Connecting the entire dyadic circuit to the weak one-mark map

ONE-DIRECTION.md §1. The lower factor is evaluated as (T+cH+C)H+D.
The 43 selected coordinates run from row zero to row 42. All the
preceding coefficient identities hold in every degree.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def seedA (z : SeedVector) :=
  ((seedPrefix z).T+seedU 7 z)*((seedPrefix z).T+seedU 11 z)

def seedG (z : SeedVector) :=
  ((seedPrefix z).T+C (slot 15 z)*(seedPrefix z).H+seedLow 16 z)*(seedPrefix z).H+seedLow 23 z

def seedF (z : SeedVector) := seedA z+C (slot 30 z)*seedG z+seedV 31 z

def seedY (z : SeedVector) := seedF z * seedG z + seedV 37 z

def seedMap (z : SeedVector) : SeedVector := fun j => (seedY z).coeff j.val

variable {s : List ℤ}

theorem seedGood.head (h : seedGood s) :
    PolyModels (seedPoint s) (jetA (jetParam s)) seedA :=
  (h.twelve.plus (h.upper 7)).product (h.twelve.plus (h.upper 11))

theorem seedGood.second (h : seedGood s) :
    PolyModels (seedPoint s) (jetG (jetParam s)) seedG :=
  (((h.twelve.plus (h.octic.times (h.model 15))).plus (h.small 16)).product h.octic).plus
    (h.small 23)

theorem seedGood.first (h : seedGood s) :
    PolyModels (seedPoint s) (jetF (jetParam s)) seedF :=
  (h.head.plus (h.second.times (h.model 30))).plus (h.old 31)

theorem seedGood.family (h : seedGood s) :
    PolyModels (seedPoint s) (jetY (jetParam s)) seedY :=
  (h.first.product h.second).plus (h.old 37)

theorem seedGood.map (h : seedGood s) (i : Fin 43) :
    JetModels (seedPoint s) (jetAt (jetY (jetParam s)) i.val) (fun x => seedMap x i) :=
  h.family.row i.val

theorem seedU_mem (j : ℕ) (z : SeedVector) : seedU j z ∈ (seedPrefix z).U :=
  (seedPrefix z).U.add_mem (mul_C_mem _ (H_mem _))
    (early_le_U _ (early.add_mem (early.add_mem (mul_C_mem _ early_X4)
      (mul_C_mem _ early_X2)) (mul_C_mem _ early_X)))

theorem seedV_mem (j : ℕ) (z : SeedVector) : seedV j z ∈ (seedPrefix z).V :=
  (seedPrefix z).V.add_mem ((seedPrefix z).V.add_mem (mul_C_mem _ (T_mem _))
    (U_le_V _ (seedU_mem (j+1) z))) (constant_in (early_le_V _ early_one) _)

theorem seedLow_le (j : ℕ) (z : SeedVector) : (seedLow j z).natDegree ≤ 6 := by
  unfold seedLow
  compute_degree!

end
end StructureCompetition.PencilSelection
