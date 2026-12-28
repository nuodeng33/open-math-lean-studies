module
public import Ch6Upper.SevenFlagOriginalGeneric
public import Ch6Upper.TypicalCostActual

@[expose] public section

/-! Density and simultaneous local control for the actual degree-44 chart. -/
namespace MF25.SevenFlag
open Set MultiplicationBudget MultiplicationBudget.AlgebraicBoundary
open Ch6Upper.GenericFiniteFibers Ch6Upper.TypicalCost
noncomputable section
set_option maxHeartbeats 2700000
attribute [local irreducible] flag44Values flag44Parts flag44Formal flag44FormalLambda

/-- Formula (17) in the full leading-nonzero locus. The two coordinate
guards are part of flag44HasChart. -/
def guardedOutputs : Set (Fin 45 → ℝ) :=
  {y | y (Fin.last 44) ≠ 0 ∧ flag44HasChart y}

theorem guarded_subset : guardedOutputs ⊆ exactOutputs 7 44 := by
  rintro y ⟨hy, x, _, _, hx⟩
  have eq := (flag44_formal_values_real x).trans (funext hx)
  have lead : MvPolynomial.eval x (flag44Formal (Fin.last 44)) ≠ 0 := by
    exact (congrFun eq (Fin.last 44)).trans_ne hy
  rw [← eq]
  exact flag44Output_actual x lead

/-- The exceptional polynomial can be avoided inside every open set of
exact degree. Thus adjoining the discarded histories cannot create density. -/
theorem degree44_density_iff :
    DenseAt 7 44 ↔
      ∀ y : Fin 45 → ℝ, y (Fin.last 44) ≠ 0 → y ∈ closure guardedOutputs := by
  constructor
  · intro hd y hy
    obtain ⟨q, _, hO, hD, good⟩ := original_seven44_generic_chart_finite_uniform
    rw [mem_closure_iff]
    intro U ho hu
    have hopen : IsOpen {z : Fin 45 → ℝ | z (Fin.last 44) ≠ 0} :=
      isOpen_ne_fun (continuous_apply _) continuous_const
    obtain ⟨z, ⟨hz, hlead⟩, hzq⟩ :=
      dense_iff_inter_open.mp hD _ (ho.inter hopen) ⟨y, hu, hy⟩
    obtain ⟨w, ⟨hw, hq⟩, hit⟩ := mem_closure_iff.mp (hd z hlead) _ (ho.inter hO) ⟨hz, hzq⟩
    exact ⟨w, hw, hit.1, (good w hq).1 hit⟩
  · intro h y hy
    exact closure_mono guarded_subset (h y hy)

theorem degree44_no_gap_iff :
    H 7 44 = ∅ ↔
      ∀ y : Fin 45 → ℝ, y (Fin.last 44) ≠ 0 → y ∈ closure guardedOutputs := by
  rw [← degree44_density_iff, ← dense_iff_ambient, H, compl_empty_iff, dense_iff_closure_eq]

/-- For any finite list of rational functions the same neighborhood and
bound work for every preimage, both reciprocal guards and the whole list. -/
theorem guarded_rational_control {k : ℕ}
    (p q : Fin k → MvPolynomial (Fin 45) ℝ) (hq : ∀ i, q i ≠ 0) :
    ∃ C : MvPolynomial (Fin 45) ℝ, C ≠ 0 ∧
      IsOpen {y | MvPolynomial.eval y C ≠ 0} ∧ Dense {y | MvPolynomial.eval y C ≠ 0} ∧
      ∀ y : Fin 45 → ℝ, MvPolynomial.eval y C ≠ 0 →
        (y ∈ exactOutputs 7 44 ↔ y ∈ guardedOutputs) ∧
        {x : Fin 45 → ℝ | flag44Values x = y}.Finite ∧
        ∃ W : Set (Fin 45 → ℝ), IsOpen W ∧ y ∈ W ∧ W ⊆ {u | MvPolynomial.eval u C ≠ 0} ∧
          ∃ M : ℝ, 0 < M ∧ ∀ u ∈ W, ∀ x : Fin 45 → ℝ, flag44Values x = u →
            (∀ j, |x j| ≤ M) ∧ flag44Lambda x ≠ 0 ∧ |1 / flag44Lambda x| ≤ M ∧
            x 26 ≠ 0 ∧ |1 / x 26| ≤ M ∧
            ∀ i : Fin k, MvPolynomial.eval x (q i) ≠ 0 ∧
              |MvPolynomial.eval x (p i) / MvPolynomial.eval x (q i)| ≤ M := by
  obtain ⟨A, ha, _, _, hfix⟩ := original_seven44_generic_chart_finite_uniform
  obtain ⟨B, hb, _, _, hfun⟩ := generic_uniform_rational_bounds_of_jacobian_det_ne_zero
    flag44Formal flag44_exact_rank p q hq
  have hc := mul_ne_zero ha hb
  obtain ⟨ho, hd⟩ := isOpen_and_dense_nonzero_locus hc
  refine ⟨A * B, hc, ho, hd, ?_⟩
  intro y hy
  have h := hy
  rw [map_mul] at h
  obtain ⟨hA, hB⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hchart, hfin, _, U, ou, hU, _, a, hpa, hu⟩ := hfix y hA
  obtain ⟨_, _, V, ov, hV, b, _, hv⟩ := hfun y hB
  refine ⟨⟨fun hit => ⟨hit.1, hchart hit⟩, fun hit => guarded_subset hit⟩, hfin,
    (U ∩ V) ∩ {z | MvPolynomial.eval z (A * B) ≠ 0}, (ou.inter ov).inter ho,
    ⟨⟨hU,hV⟩,hy⟩, inter_subset_right, max a b, hpa.trans_le (le_max_left _ _), ?_⟩
  rintro z ⟨⟨hzu,hzv⟩,_⟩ x hx
  obtain ⟨hcoords, hl, hil, he, hie⟩ := hu z hzu x hx
  obtain ⟨_, hpq⟩ := hv z hzv x ((flag44_formal_values_real x).trans hx)
  refine ⟨fun i => (hcoords i).trans (le_max_left _ _), hl, hil.trans (le_max_left _ _),
    he, hie.trans (le_max_left _ _), ?_⟩
  exact fun i => ⟨(hpq i).1, (hpq i).2.trans (le_max_right _ _)⟩

#print axioms guarded_subset
#print axioms degree44_density_iff
#print axioms degree44_no_gap_iff
#print axioms guarded_rational_control
end
end MF25.SevenFlag
