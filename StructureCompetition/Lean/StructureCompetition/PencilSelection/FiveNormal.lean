module

public import StructureCompetition.PencilSelection.FiveTransform

/-!
# An open chart for normalized degree-twenty-four coefficients

PENCIL-SELECTION.md §4. Use the leading coefficient and the input
translation as the two free real directions omitted by the centered
monic section.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection

abbrev FirstVector := Fin 23 → ℝ

def firstRows (p : ℝ[X]) : FirstVector := fun i => p.coeff i.val

def centered24 (p : ℝ[X]) := p.Monic ∧ p.natDegree = 24 ∧ p.coeff 23 = 0

def shiftFive (x : FiveVector) := -(x 24)⁻¹*x 23/24

def normalFive (x : FiveVector) : FirstVector := fun i =>
  changeFive (x 24)⁻¹ (shiftFive x) x ⟨i.val,by omega⟩

variable {p q : ℝ[X]} {x : FiveVector}

theorem centered24.ext (hp : centered24 p) (hq : centered24 q)
    (he : firstRows p = firstRows q) : p=q := by
  ext i
  by_cases hi : i < 23
  · exact congrFun he ⟨i,hi⟩
  rcases (show i=23 ∨ i=24 ∨ 24 < i by omega) with rfl|rfl|ht
  · rw [hp.2.2,hq.2.2]
  · exact (show p.coeff 24 = 1 from hp.2.1 ▸ hp.1.coeff_natDegree).trans
      (show q.coeff 24 = 1 from hq.2.1 ▸ hq.1.coeff_natDegree).symm
  rw [coeff_eq_zero_of_natDegree_lt (hp.2.1.trans_lt ht),
    coeff_eq_zero_of_natDegree_lt (hq.2.1.trans_lt ht)]

theorem five_rows_surjective (x : FiveVector) :
    ∃ p, p.natDegree ≤ 24 ∧ fiveRows p=x := by
  let p : ℝ[X] := ∑ j : Fin 25, C (x j)*X^j.val
  refine ⟨p,natDegree_sum_le_of_forall_le _ _ (fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by omega)),?_⟩
  funext i
  rw [fiveRows,← lcoeff_apply]
  unfold p
  rw [map_sum,Finset.sum_eq_single i]
  · rw [lcoeff_apply,coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ hj
    rw [lcoeff_apply,coeff_C_mul_X_pow,ite_eq_right (fun h => hj (Fin.ext h.symm))]
  simp

theorem normalFive_continuous (hx : x 24 ≠ 0) : ContinuousAt normalFive x := by
  have ha : ContinuousAt (fun u : FiveVector => (u 24)⁻¹) x :=
    (continuous_apply _).continuousAt.inv₀ hx
  have ht : ContinuousAt shiftFive x :=
    (ha.neg.mul (continuous_apply _).continuousAt).div_const 24
  apply continuousAt_pi.mpr
  intro i
  unfold normalFive changeFive
  apply tendsto_finsetSum
  intro j _
  exact (((ha.mul (polynomial_continuous (five_entry_poly _)).continuousAt).const_mul _).mul
    (ht.pow _)).tendsto

theorem normalFive_rows (hd : p.natDegree ≤ 24) :
    normalFive (fiveRows p) = firstRows (taylor (shiftFive (fiveRows p)) (monicAt 24 p)) := by
  funext i
  unfold normalFive
  rw [changeFive_rows _ _ hd]
  rfl

theorem centered24.normal (hp : centered24 p) : normalFive (fiveRows p) = firstRows p := by
  have ht : p.coeff 24 = 1 := hp.2.1 ▸ hp.1.coeff_natDegree
  have hs : shiftFive (fiveRows p) = 0 := by
    change -(p.coeff 24)⁻¹*p.coeff 23/24=0
    rw [hp.2.2,mul_zero,zero_div]
  rw [normalFive_rows hp.2.1.le,hs,taylor_zero,monicAt,ht,inv_one,map_one,one_mul]

end
end StructureCompetition.PencilSelection
