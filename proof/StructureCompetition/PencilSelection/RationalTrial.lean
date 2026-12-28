module

public import StructureCompetition.PencilSelection.RationalRows

/-!
# Rational normalization of full input vectors

PAIR-OBSTRUCTION.md §5. Translation uses a globally finite sum
on the input window. Only the two pivot tests are needed for
regularity of the normalized coefficient maps.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {x : TrialSpace} {p q : TrialSpace → ℝ[X]} {u : TrialSpace → ℝ}

theorem trial_upper (x : TrialSpace) : TrialRows x upper := by
  intro k
  simp only [upper,coeff_unpack]
  by_cases h : k < 65
  · simp only [dite_eq_left h]
    exact .linear ((EuclideanSpace.proj (𝕜 := ℝ) (⟨k,h⟩ : Fin 65)).comp
      (ContinuousLinearMap.fst ℝ Ambient Ambient))
  simp only [dite_eq_right h]
  exact .const _

theorem trial_lower (x : TrialSpace) : TrialRows x lower := by
  intro k
  simp only [lower,coeff_unpack]
  by_cases h : k < 65
  · simp only [dite_eq_left h]
    exact .linear ((EuclideanSpace.proj (𝕜 := ℝ) (⟨k,h⟩ : Fin 65)).comp
      (ContinuousLinearMap.snd ℝ Ambient Ambient))
  simp only [dite_eq_right h]
  exact .const _

theorem unpack_cap (z : Ambient) : (unpack z).natDegree ≤ 64 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_unpack,dite_eq_right (by omega : ¬n < 65)]

theorem TrialRows.taylor (hp : TrialRows x p) {d : ℕ} (hd : ∀ y, (p y).natDegree ≤ d)
    (hu : TrialScalar x u) : TrialRows x (fun y => taylor (u y) (p y)) := by
  intro k
  simp only [translated_row (hd _)]
  exact trial_sum _ (fun j _ => ((TrialScalar.const _).mul (hp (j+k))).mul (hu.pow j))

theorem TrialRows.monic (hp : TrialRows x p) {n : ℕ} (hn : (p x).coeff n ≠ 0) :
    TrialRows x (fun y => monicAt n (p y)) :=
  hp.scale ((hp n).inv hn)

theorem TrialRows.erase (hp : TrialRows x p) (hq : TrialRows x q)
    (hn : (p x).coeff 24 ≠ 0) : TrialRows x (fun y => eraseHead (p y) (q y)) :=
  hq.sub ((hp.monic hn).scale (hq 24))

theorem Pivotal.shift_rule (h : Pivotal (upper x) (lower x)) :
    TrialScalar x (fun y => trialShift (upper y)) :=
  (((trial_upper x).monic h.1 23).neg).div_const 24

theorem Pivotal.first_rule (h : Pivotal (upper x) (lower x)) :
    TrialRows x (fun y => trialFirst (upper y)) :=
  ((trial_upper x).monic h.1).taylor (d := 64)
    (fun y => (natDegree_C_mul_le ..).trans (unpack_cap y.1)) h.shift_rule

theorem erase_cap (y : TrialSpace) : (eraseHead (upper y) (lower y)).natDegree ≤ 64 :=
  (natDegree_sub_le ..).trans (max_le (unpack_cap y.2)
    ((natDegree_C_mul_le ..).trans ((natDegree_C_mul_le ..).trans (unpack_cap y.1))))

theorem Pivotal.second_rule (h : Pivotal (upper x) (lower x)) :
    TrialRows x (fun y => trialSecond (upper y) (lower y)) :=
  (((trial_upper x).erase (trial_lower x) h.1).monic h.2).taylor (d := 64)
    (fun y => (natDegree_C_mul_le ..).trans (erase_cap y)) h.shift_rule

theorem Pivotal.product_rule (h : Pivotal (upper x) (lower x)) :
    TrialRows x (fun y => trialProduct (upper y) (lower y)) :=
  (trial_upper x).mul ((trial_upper x).erase (trial_lower x) h.1)

end
end StructureCompetition.PencilSelection
