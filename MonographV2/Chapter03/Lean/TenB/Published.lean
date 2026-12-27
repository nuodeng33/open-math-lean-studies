module
public import TenB.Main

/-! Chapter 3, Section 3.1. Return to actual polynomials and all 33
ordered coordinates. The norm is the supremum over coefficients 0 through 32. -/
@[expose] public section
namespace MultiplicationBudget.TenB
open OrderedB BBoxes Polynomial MatrixCertificates.Dyadic Cubic32
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 48000

theorem marker_gap :
    (∀ i j : Idx, i ≠ j → 9908813703922518183310 ≤
      |marker centers i - marker centers j| - 2 * radius) ∧
    |marker centers (0,false) - marker centers (0,true)| - 2 * radius =
      9908813703922518183310 := by
  decide +kernel

theorem coefficient_ball_radius : scaled BBoxes.eta = (2^48 : ℝ)⁻¹ := by
  norm_num [scaled,BBoxes.eta,scale]

theorem coefficient_top : base 32 = 1 := by
  change scaled (target 32) = 1
  rw [show target 32 = scale by decide +kernel]
  norm_num [scaled,scale]

theorem polynomial_ext {p q : ℝ[X]} (hp : p.natDegree ≤ 32) (hq : q.natDegree ≤ 32)
    (he : vec p = vec q) : p = q := by
  ext i
  by_cases hi : i < 33
  · exact congrFun he ⟨i,hi⟩
  rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)]

/-- A common open cube with ten different ordered real tuples, even for
targets which themselves have nonzero odd coefficients. -/
theorem published_ordered_fibers :
    10 ≤ N ∧
    ∃ y : ℝ[X], y.Monic ∧ y.natDegree = 32 ∧ y.comp (-X) = y ∧
      ∀ z : ℝ[X], z.natDegree ≤ 32 →
        ‖vec z - vec y‖ < (2^48 : ℝ)⁻¹ →
        ∃ g : Idx → Slots ℝ, Function.Injective g ∧ ∀ i, raw (g i) = z := by
  have hy : Near base := by
    intro i
    change |base i - base i| ≤ scaled eta
    rw [sub_self,abs_zero]
    exact eta_pos.le
  obtain ⟨f,_,_⟩ := cube hy
  let a := f (0,false)
  let y := raw a.val
  have eq : vec y = base := a.property
  have bd : y.natDegree ≤ 32 := (raw_budget a.val).2
  have top : y.coeff 32 = 1 := (congrFun eq 32).trans coefficient_top
  refine ⟨degree_ten,y,monic_of_natDegree_le_of_coeff_eq_one 32 bd top,
    natDegree_eq_of_le_of_coeff_ne_zero bd (by rw [top]; exact one_ne_zero),?_,?_⟩
  · ext i
    rw [coeff_neg]
    by_cases hi : i < 33
    · have v : y.coeff i = base ⟨i,hi⟩ := congrFun eq ⟨i,hi⟩
      rw [v]
      exact base_fix ⟨i,hi⟩
    rw [coeff_eq_zero_of_natDegree_lt (by omega : y.natDegree < i),mul_zero]
  · intro z hz h
    rw [eq,←coefficient_ball_radius,←dist_eq_norm] at h
    have hnear := near_ball (Metric.mem_ball.mpr h)
    obtain ⟨g,inj,_⟩ := cube hnear
    refine ⟨fun i => (g i).val,?_,?_⟩
    · intro i j hij
      exact inj (Subtype.ext hij)
    · intro i
      exact polynomial_ext (raw_budget (g i).val).2 hz (g i).property

#print axioms marker_gap
#print axioms published_ordered_fibers
end
end MultiplicationBudget.TenB
