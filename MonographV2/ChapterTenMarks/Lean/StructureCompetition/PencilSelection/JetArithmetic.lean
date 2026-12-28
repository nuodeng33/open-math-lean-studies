module

public import StructureCompetition.PencilSelection.PairPenalty
public import StructureCompetition.PencilSelection.JetChart

/-!
# Interpreting integer center and linear terms

ONE-DIRECTION.md §1. The exponent of a sum equalizes the denominators.
The product rule is proved for each coordinate before summation.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev SeedVector := Fin 43 → ℝ

def jetRadius : ℝ := 1/2^100

def jetBox (p : SeedVector) := Metric.closedBall p jetRadius

def DyadicJet.value (u : DyadicJet) : ℝ := (u.center : ℝ) / (jetScale u.weight : ℝ)

def DyadicJet.entry (u : DyadicJet) (i : Fin 43) : ℝ :=
  (u.row i.val : ℝ) / (jetScale u.weight : ℝ)

def DyadicJet.evaluate (u : DyadicJet) (z : SeedVector) := ∑ i, u.entry i*z i

theorem jetRadius_pos : 0 < jetRadius := by unfold jetRadius;positivity

theorem box_center (p : SeedVector) : p ∈ jetBox p :=
  Metric.mem_closedBall_self jetRadius_pos.le

theorem jetScale_pos (n : ℕ) : 0 < (jetScale n : ℝ) := by
  unfold jetScale jetUnit
  positivity

theorem jetScale_add (k n : ℕ) :
    (jetScale (k+n) : ℝ) = (jetScale k : ℝ)*(jetScale n : ℝ) := by
  rw [jetScale,jetScale,jetScale,pow_add,Int.cast_mul]

theorem jetScale_raise {n k : ℕ} (h : n ≤ k) (a : ℤ) :
    ((jetScale (k-n)*a : ℤ) : ℝ)/(jetScale k : ℝ) = (a:ℝ)/(jetScale n : ℝ) := by
  have he := jetScale_add (k-n) n
  rw [Nat.sub_add_cancel h] at he
  rw [Int.cast_mul,he,mul_div_mul_left _ _ (jetScale_pos _).ne']

theorem jetAdd_value (x y : DyadicJet) : (jetAdd x y).value = x.value+y.value := by
  simp only [DyadicJet.value,jetAdd,Int.cast_add,add_div]
  rw [jetScale_raise (le_max_left ..),jetScale_raise (le_max_right ..)]

theorem jetAdd_entry (x y : DyadicJet) (j : Fin 43) :
    (jetAdd x y).entry j = x.entry j+y.entry j := by
  simp only [DyadicJet.entry,jetAdd,Int.cast_add,add_div]
  rw [jetScale_raise (le_max_left ..),jetScale_raise (le_max_right ..)]

theorem jetAdd_evaluate (x y : DyadicJet) (z : SeedVector) :
    (jetAdd x y).evaluate z = x.evaluate z+y.evaluate z := by
  simp only [DyadicJet.evaluate,jetAdd_entry,add_mul,Finset.sum_add_distrib]

theorem jetMul_value (x y : DyadicJet) : (jetMul x y).value = x.value*y.value := by
  simp only [DyadicJet.value,jetMul,Int.cast_mul,jetScale_add,div_mul_div_comm]

theorem jetMul_entry (x y : DyadicJet) (j : Fin 43) :
    (jetMul x y).entry j = x.entry j*y.value+x.value*y.entry j := by
  simp only [DyadicJet.value,DyadicJet.entry,jetMul,Int.cast_add,Int.cast_mul,
    jetScale_add,div_mul_div_comm,add_div]

theorem jetMul_evaluate (x y : DyadicJet) (z : SeedVector) :
    (jetMul x y).evaluate z = x.evaluate z*y.value+x.value*y.evaluate z := by
  simp only [DyadicJet.evaluate,jetMul_entry,add_mul,Finset.sum_add_distrib,
    Finset.mul_sum,Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => by ring)
  exact Finset.sum_congr rfl (fun i _ => by ring)

end
end StructureCompetition.PencilSelection
