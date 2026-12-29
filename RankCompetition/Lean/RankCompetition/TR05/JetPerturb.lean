module

public import RankCompetition.TR05.JetWindow

/-!
Changing a single coordinate makes each value coefficient vary exactly linearly.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {K Q : Type} [DecidableEq K] (H : Chart K Q)
    (p : K → ℝ[X]) (k : K) (m : ℕ)

def perturbCoord (i : K) := p i + if i = k then X^m else 0

theorem perturbCoord_value (z : Q) : basePoly H.mask (perturbCoord p k m) z =
    basePoly H.mask p z + anglePoly H.mask p k z * X^m := by
  rw [anglePoly,basePoly,basePoly]
  by_cases h : k ∈ H.mask z
  · have he : ∏ i ∈ (H.mask z).erase k, perturbCoord p k m i =
        ∏ i ∈ (H.mask z).erase k, p i := by
      apply prod_congr rfl
      intro i hi
      simp [perturbCoord,(mem_erase.mp hi).1]
    rw [ite_eq_left h,← mul_prod_erase _ (perturbCoord p k m) h,he,← mul_prod_erase _ p h]
    simp only [perturbCoord,ite_true]
    ring
  rw [ite_eq_right h,zero_mul,add_zero]
  exact prod_congr rfl fun i hi => by simp [perturbCoord,ne_of_mem_of_not_mem hi h]

theorem perturbCoord_coeff (j : ℕ) : term (basePoly H.mask (perturbCoord p k m)) j =
    term (basePoly H.mask p) j + if m ≤ j then term (anglePoly H.mask p k) (j-m) else 0 := by
  funext z
  simp only [term,perturbCoord_value,coeff_add,coeff_mul_X_pow',Pi.add_apply]
  split <;> rfl

theorem same_angle {f : K → ℝ[X]} {d : ℕ} (he : ∀ i, red d (f i) = red d (p i))
    (h : K) {j : ℕ} (hj : j < d) :
    term (anglePoly H.mask f h) j = term (anglePoly H.mask p h) j := by
  funext z
  have hz : red d (anglePoly H.mask f h z) = red d (anglePoly H.mask p h z) := by
    unfold anglePoly
    split
    · simp only [map_prod,he]
    rfl
  exact sub_eq_zero.mp (by
    rw [term,term,← coeff_sub]
    exact X_pow_dvd_iff.mp (red_eq.mp hz) _ hj)

theorem perturbCoord_angle (h : K) {j : ℕ} (hj : j < m) :
    term (anglePoly H.mask (perturbCoord p k m) h) j = term (anglePoly H.mask p h) j := by
  refine same_angle H p ?_ h hj
  intro i
  rw [red_eq,perturbCoord]
  split <;> simp

end RankCompetition.TR05.Jet
