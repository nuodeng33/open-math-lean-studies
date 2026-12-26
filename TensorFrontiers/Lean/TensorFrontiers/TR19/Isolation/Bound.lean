module

public import TensorFrontiers.Exact.Atoms
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Tactic

/-!
# Bounding the isolated points of a sign test

A finite accepted set has no interior. Each accepted point must annul a
nonzero guard on the axis. Cauchy's estimate then bounds that point by a
natural number computed directly from the integer coefficients.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open TensorFrontiers.Exact Polynomial Filter Topology
open scoped Polynomial Classical NNReal

namespace TensorFrontiers.TR19.Isolation

def height (p : ℤ[X]) : ℕ :=
  (Finset.range p.natDegree).sup fun i => (p.coeff i).natAbs

def bound (S : Finset ℤ[X]) : ℕ := S.sup height + 1

theorem bound_pos (S : Finset ℤ[X]) : 0 < bound S := Nat.succ_pos _

theorem map_real_ne {p : ℤ[X]} (hp : p ≠ 0) : p.map (Int.castRingHom ℝ) ≠ 0 :=
  (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℝ))).mpr hp

private theorem cauchy_le {p : ℤ[X]} (hp : p ≠ 0) :
    ((p.map (Int.castRingHom ℝ)).cauchyBound : ℝ) ≤ (height p : ℝ) + 1 := by
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hcast : (Int.castRingHom ℝ) p.leadingCoeff ≠ 0 := by simpa using hlead
  have hl : 1 ≤ (‖(p.map (Int.castRingHom ℝ)).leadingCoeff‖₊ : ℝ) := by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hcast, coe_nnNorm, Real.norm_eq_abs]
    change (1 : ℝ) ≤ |(p.leadingCoeff : ℝ)|
    exact_mod_cast Int.one_le_abs hlead
  have hu : (Finset.range (p.map (Int.castRingHom ℝ)).natDegree).sup
      (fun i => ‖(p.map (Int.castRingHom ℝ)).coeff i‖₊) ≤ (height p : ℝ≥0) := by
    rw [natDegree_map_of_leadingCoeff_ne_zero _ hcast, Finset.sup_le_iff]
    intro i hi
    have h : (p.coeff i).natAbs ≤ height p := Finset.le_sup (f := fun j => (p.coeff j).natAbs) hi
    apply NNReal.coe_le_coe.mp
    rw [coeff_map, coe_nnNorm, Real.norm_eq_abs]
    simpa using (show ((p.coeff i).natAbs : ℝ) ≤ (height p : ℝ) by exact_mod_cast h)
  rw [cauchyBound, NNReal.coe_add, NNReal.coe_one, NNReal.coe_div]
  apply add_le_add _ le_rfl
  exact (div_le_self (NNReal.coe_nonneg _) hl).trans (by simpa using NNReal.coe_le_coe.mpr hu)

theorem root_lt_bound {S : Finset ℤ[X]} {p : ℤ[X]} (hm : p ∈ S) (hp : p ≠ 0)
    {z : ℝ} (hz : p.eval₂ (Int.castRingHom ℝ) z = 0) : |z| < (bound S : ℝ) := by
  rw [← eval_map] at hz
  have h := NNReal.coe_lt_coe.mpr (IsRoot.norm_lt_cauchyBound (map_real_ne hp) (a := z) hz)
  rw [coe_nnNorm, Real.norm_eq_abs] at h
  refine (h.trans_le (cauchy_le hp)).trans_le ?_
  unfold bound
  exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := height) hm) 1

variable {ι : Type*} {A : Test ι} {i : ι}

/-- A finite accepted set gives an integer upper bound for every accepted
value, with no need to evaluate any real root. -/
theorem finite_test_bound (hs : A.Sound)
    (hf : {z : ℝ | A.accepts (axis i z)}.Finite)
    {z : ℝ} (hz : A.accepts (axis i z)) :
    |z| < (bound (A.polynomials i) : ℝ) := by
  have hm : z ∈ A.boundaryRoots i := by
    by_contra hn
    have hav := hf.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite z)
    obtain ⟨t, ht, he⟩ := (hav.and
      ((Test.neighborhood hn).filter_mono nhdsWithin_le_nhds)).exists
    exact ht ((hs _ _ he).mp hz)
  obtain ⟨f, hf, hr⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf
  have hr' := Multiset.mem_toFinset.mp hr
  have hn : p.map (Int.castRingHom ℝ) ≠ 0 := by
    rintro he
    simp [he] at hr'
  apply root_lt_bound hp (fun e => hn (by rw [e, Polynomial.map_zero]))
  rw [← eval_map]
  exact (mem_roots hn).mp hr'

end TensorFrontiers.TR19.Isolation
