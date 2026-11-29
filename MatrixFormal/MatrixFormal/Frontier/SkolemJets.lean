import MatrixFormal.Frontier.SkolemTangencies
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity

/-! Turning a zero of finite order into a nondegenerate zero minimum.
The nonflat-jet hypothesis is explicit. No oracle or algorithm is asserted
to exist. All derivative statements concern the full real line, so closed
interval endpoints are included in the zero equivalence.
-/
namespace SkolemJets

def energy (j : ℕ → ℝ → ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range r, (j k t)^2
def slope (j : ℕ → ℝ → ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range r, 2 * j k t * j (k+1) t
def curvature (j : ℕ → ℝ → ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range r, 2 * (j (k+1) t ^ 2 + j k t * j (k+2) t)

theorem hasDeriv_energy {j : ℕ → ℝ → ℝ}
    (hj : ∀ k t, HasDerivAt (j k) (j (k+1) t) t) (r : ℕ) (t : ℝ) :
    HasDerivAt (energy j r) (slope j r t) t := by
  have hh (k : ℕ) (_ : k ∈ Finset.range r) :
      HasDerivAt (fun t => j k t ^ 2) (2 * j k t * j (k+1) t) t := by
    convert (hj k t).mul (hj k t) using 1
    · funext s; simp [pow_two]
    · ring
  convert HasDerivAt.sum hh using 1
  funext s; simp [energy, Finset.sum_apply]

theorem hasDeriv_slope {j : ℕ → ℝ → ℝ}
    (hj : ∀ k t, HasDerivAt (j k) (j (k+1) t) t) (r : ℕ) (t : ℝ) :
    HasDerivAt (slope j r) (curvature j r t) t := by
  have hh (k : ℕ) (_ : k ∈ Finset.range r) :
      HasDerivAt (fun t => 2 * j k t * j (k+1) t)
        (2 * (j (k+1) t ^ 2 + j k t * j (k+2) t)) t := by
    convert ((hj k t).const_mul 2).mul (hj (k+1) t) using 1; ring
  convert HasDerivAt.sum hh using 1
  funext s; simp [slope, Finset.sum_apply]

theorem energy_nonneg (j : ℕ → ℝ → ℝ) (r : ℕ) (t : ℝ) : 0 ≤ energy j r t :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem nondegenerate_at_first_nonzero {j : ℕ → ℝ → ℝ} {r : ℕ} {t : ℝ}
    (hr : 0 < r) (hz : ∀ k < r, j k t = 0) (hn : j r t ≠ 0) :
    energy j r t = 0 ∧ slope j r t = 0 ∧ curvature j r t = 2 * j r t ^ 2 := by
  have e : energy j r t = 0 := Finset.sum_eq_zero (fun i hi => by
    simp [hz i (Finset.mem_range.mp hi)])
  have s : slope j r t = 0 := Finset.sum_eq_zero (fun i hi => by
    simp [hz i (Finset.mem_range.mp hi)])
  refine ⟨e,s,?_⟩
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [curvature, Finset.sum_range_succ]
  have rest : ∑ i ∈ Finset.range u, 2 * (j (i+1) t ^ 2 + j i t * j (i+2) t) = 0 :=
    Finset.sum_eq_zero (fun i hi => by
      have := Finset.mem_range.mp hi
      simp [hz i (by omega), hz (i+1) (by omega)])
  rw [rest, hz u (by omega)]
  ring

/-- Under a finite nonflat-jet bound, one can ask separate queries about
existence of a nondegenerate zero minimum. Other zeros of the queried
energy need not themselves be nondegenerate. -/
theorem bounded_iff_some_nondegenerate_energy {j : ℕ → ℝ → ℝ}
    (lo hi : ℝ) (d : ℕ)
    (hfinite : ∀ t ∈ Set.Icc lo hi, ∃ k < d, j k t ≠ 0) :
    (∃ t ∈ Set.Icc lo hi, j 0 t = 0) ↔
      ∃ r, 0 < r ∧ r < d ∧ ∃ t ∈ Set.Icc lo hi,
        energy j r t = 0 ∧ slope j r t = 0 ∧ 0 < curvature j r t := by
  classical
  constructor
  · rintro ⟨t, ht, h0⟩
    obtain ⟨k, hkd, hnk⟩ := hfinite t ht
    have h : ∃ i, j i t ≠ 0 := ⟨k, hnk⟩
    let r := Nat.find h
    have hr : j r t ≠ 0 := Nat.find_spec h
    have hpos : 0 < r := Nat.pos_of_ne_zero (by intro e; exact hr (e ▸ h0))
    have bound : r ≤ k := Nat.find_min' h hnk
    have hlow (i : ℕ) (hi' : i < r) : j i t = 0 := by
      by_contra hh
      exact (Nat.find_min h hi') hh
    obtain ⟨e,s,c⟩ := nondegenerate_at_first_nonzero hpos hlow hr
    exact ⟨r,hpos,by omega,t,ht,e,s,by rw [c]; positivity⟩
  · rintro ⟨r, hr, _, t, ht, e, _, _⟩
    have leq : j 0 t ^ 2 ≤ energy j r t :=
      Finset.single_le_sum (fun i _ => sq_nonneg (j i t)) (Finset.mem_range.mpr hr)
    refine ⟨t, ht, ?_⟩
    rw [e] at leq
    exact sq_eq_zero_iff.mp (le_antisymm leq (sq_nonneg _))

/-- A whole finite sum of squared observations uses the same single tensor
generator and input vector. Only its output vector changes with r. -/
theorem energy_realization {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : Matrix ι ι ℝ) (us : ℕ → ι → ℝ) (v : ι → ℝ) (r : ℕ) (t : ℝ) :
    SkolemTangencies.observation (SkolemTangencies.generator a a)
      (fun p => ∑ k ∈ Finset.range r, SkolemTangencies.vecPair (us k) (us k) p)
      (SkolemTangencies.vecPair v v) t =
      energy (fun k => SkolemTangencies.observation a (us k) v) r t := by
  unfold energy
  simp_rw [← SkolemTangencies.squared_observation]
  unfold SkolemTangencies.observation
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]

#print axioms bounded_iff_some_nondegenerate_energy
#print axioms energy_realization
end SkolemJets
