module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.LinearCombination

/-!
# Convexity of the clipped t-mass

The weighted inequality follows from the finite-dimensional Minkowski
inequality. It treats t=1 and the moving threshold in the same proof.
-/
@[expose] public section

namespace StructureCompetition.CubicMenus

variable {b t : ℝ} {n : ℕ}

noncomputable def excessMass (b t s : ℝ) : ℝ := max (s^(1/t)-b) 0 ^ t

lemma excessMass_nonneg (b t s : ℝ) : 0 ≤ excessMass b t s :=
  Real.rpow_nonneg (le_max_right _ _) _

@[simp] lemma excessMass_zero (hb : 0 ≤ b) (ht : 0 < t) :
    excessMass b t 0 = 0 := by
  rw [excessMass,Real.zero_rpow (one_div_ne_zero ht.ne'),zero_sub,max_eq_right (neg_nonpos.mpr hb),
    Real.zero_rpow ht.ne']

lemma excessMass_power (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) :
    excessMass b t (x^t) = max (x-b) 0 ^ t := by
  rw [excessMass,one_div,Real.rpow_rpow_inv hx ht.ne']

lemma weighted_root_power (ht : 0 < t) {w x : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) :
    |w^(1/t) * x| ^ t = w*x^t := by
  rw [abs_of_nonneg (by positivity),Real.mul_rpow (by positivity) hx,one_div,
    Real.rpow_inv_rpow hw ht.ne']

/-- Jensen's inequality for the cost of the excess of a mass. -/
theorem excessMass_jensen {ι : Type*} (s : Finset ι) (hb : 0 ≤ b) (ht : 1 ≤ t)
    (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (hw1 : ∑ i ∈ s, w i = 1) :
    excessMass b t (∑ i ∈ s, w i*x i) ≤ ∑ i ∈ s, w i * excessMass b t (x i) := by
  have ht' : 0 < t := by linarith
  let f := fun i => (w i)^(1/t) * b
  let g := fun i => (w i)^(1/t) * max ((x i)^(1/t)-b) 0
  have hf : ∑ i ∈ s, |f i| ^ t = b^t := by
    simp only [f,weighted_root_power ht' (hw _) hb,← Finset.sum_mul,hw1,one_mul]
  have hg : ∑ i ∈ s, |g i| ^ t = ∑ i ∈ s, w i * excessMass b t (x i) := by
    exact Finset.sum_congr rfl fun i _ => weighted_root_power ht' (hw i) (le_max_right _ _)
  have hi (i : ι) : w i * x i ≤ |f i + g i|^t := by
    have hw0 := hw i
    have hx0 := hx i
    have he := weighted_root_power ht' hw0 (show 0 ≤ (x i)^(1/t) by positivity)
    rw [one_div,Real.rpow_inv_rpow hx0 ht'.ne'] at he
    rw [← he]
    apply Real.rpow_le_rpow (abs_nonneg _) _ ht'.le
    unfold f g
    rw [← mul_add,one_div,abs_of_nonneg (by positivity)]
    apply le_trans _ (le_abs_self _)
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_left ((x i)^t⁻¹-b) 0]) (by positivity)
  have h := Real.Lp_add_le s f g ht
  rw [hf,hg,one_div,Real.rpow_rpow_inv hb ht'.ne'] at h
  have hx' : 0 ≤ ∑ i ∈ s, w i * x i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hx i)
  have hg' : 0 ≤ ∑ i ∈ s, w i * excessMass b t (x i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (excessMass_nonneg _ _ _)
  have hroot := (Real.rpow_le_rpow hx' (Finset.sum_le_sum (s := s) fun i _ => hi i)
    (inv_nonneg.mpr ht'.le)).trans h
  rw [excessMass,one_div]
  refine (Real.rpow_le_rpow (le_max_right _ _) (max_le ?_ (Real.rpow_nonneg hg' (t⁻¹)))
    ht'.le).trans_eq (Real.rpow_inv_rpow hg' ht'.ne')
  rw [sub_le_iff_le_add']
  exact hroot

theorem convexOn_excessMass (hb : 0 ≤ b) (ht : 1 ≤ t) :
    ConvexOn ℝ (Set.Ici 0) (excessMass b t) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy c d hc hd hcd
  have hj := excessMass_jensen (Finset.univ : Finset Bool) hb ht
    (fun a => if a then c else d) (fun a => if a then x else y)
    (by intro i; cases i; exact hd; exact hc)
    (by intro i; cases i; exact hy; exact hx)
    (by simpa only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] using hcd)
  simpa only [Fintype.sum_bool,Bool.false_eq_true,↓reduceIte,smul_eq_mul] using hj

end StructureCompetition.CubicMenus
