module

public import StructureCompetition.Physical45.FiveUnorderedGate
public import Mathlib.Data.Fintype.EquivFin

/-! The ten regular centres for the fixed cubic, and their actual first
variations under any common perturbation of the cubic. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction

open Marks45 Transition45
noncomputable section

/-- The unordered finite check supplies regularity on all 39 variables
at every member of the genuine fibre. -/
theorem strict_slice_regular (z : StrictPhysicalFiber) :
    Marks45.Regular slice (unchart z.val) := by
  have h : Incidence z.val fiveTarget :=
    (incidence_iff z.val fiveTarget).mpr ⟨z.property.1.distinct, z.property.2⟩
  obtain ⟨k,hk⟩ := real_pivot_exists
  let p := minus z.val
  let q := plus z.val
  have hl : p < q := position_order h.roots
  have hp : marks5 p = 0 :=
    (h.five_position ((position_roots h.roots.le).mpr (Or.inr rfl))).1
  have hq : marks5 q = 0 :=
    (h.five_position ((position_roots h.roots.le).mpr (Or.inl rfl))).1
  have hr := pair_positions (k := k) hl
  have hi := pair_incidence hk hl hp hq
  have he := h.five_identified hi hr.1.symm hr.2.symm
  have hn := specialize_physical_jacobian unordered_finite_gate hk hp hq hl.ne
  have sol : model 0 (pairChart k p q) = nil fiveTarget :=
    ((incidence_iff _ fiveTarget).mp hi).2.2
  have rg : Marks45.Regular (model 0) (pairChart k p q) :=
    nonzero_regular (d := markRecord k p q) hl sol hn
  have hz : 0 < discriminant (pairChart k p q) := pair_positive hl
  have rb := (box_regular (encode_positive hz) 0).mpr (by rwa [box_decode hz])
  rw [he]
  apply (ordered_regular (boxMap 0)).mpr
  change Marks45.Regular (boxMap 0) (arrange (rearrange (encodeBox (pairChart k p q))))
  rw [arrange_rearrange]
  exact rb

/-- Arbitrary numbering of precisely the ten strict physical charts. -/
def numberFive : Fin 10 ≃ StrictPhysicalFiber := by
  letI : Finite StrictPhysicalFiber := five_strict_exact.1
  letI := Fintype.ofFinite StrictPhysicalFiber
  have hcard : Fintype.card StrictPhysicalFiber = 10 :=
    Nat.card_eq_fintype_card.symm.trans five_strict_exact.2
  exact (Fintype.equivFinOfCardEq hcard).symm

def pointFive (z : StrictPhysicalFiber) : Normal := unchart z.val

/-- Completeness quantifies over every positive-gap solution, including
those for which no legality condition was supplied. -/
theorem centres_in_order (e : Fin 10 ≃ StrictPhysicalFiber) :
    Centre fiveTarget (pointFive ∘ e) := by
  refine ⟨five_top, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (unchart_shape (e i).property.1.distinct).trans (e i).property.2.1
  · intro i
    change model 0 (chart (unchart (e i).val)) = nil fiveTarget
    rw [chart_unchart (e i).property.1.distinct]
    exact (e i).property.2.2
  · intro i
    exact unchart_pos (e i).property.1.distinct
  · intro i
    change Strict (chart (unchart (e i).val))
    rw [chart_unchart (e i).property.1.distinct]
    exact (e i).property.1
  · intro i
    exact strict_slice_regular (e i)
  · intro q hs hp hr
    have hi : Incidence (chart q) fiveTarget :=
      (incidence_iff _ _).mpr
        ⟨box_positive (positive_arrange hp), (chart_pure q).trans hs, hr⟩
    let z : StrictPhysicalFiber := ⟨chart q, hi.five_strict, (chart_pure q).trans hs, hr⟩
    refine ⟨e.symm z, ?_⟩
    rw [Function.comp_apply, e.apply_symm_apply]
    exact unchart_chart hp

theorem actual_five_centres : ∃ x : Fin 10 → Normal, Centre fiveTarget x :=
  ⟨pointFive ∘ numberFive, centres_in_order numberFive⟩

/-- The unique solution of the physical linear system at this point. -/
def actualVelocity (d : Cubic) (z : StrictPhysicalFiber) : Normal :=
  (strict_slice_regular z).choose.symm (nil d)

theorem velocity_iff (d : Cubic) (z : StrictPhysicalFiber) (u : Normal) :
    fderiv ℝ slice (pointFive z) u = nil d ↔ u = actualVelocity d z := by
  have hs := (strict_slice_regular z).choose_spec
  unfold pointFive actualVelocity
  rw [hs.fderiv]
  let L := (strict_slice_regular z).choose
  change L u = nil d ↔ u = L.symm (nil d)
  constructor
  · intro h
    exact L.injective (h.trans (L.apply_symm_apply _).symm)
  · intro h
    rw [h, L.apply_symm_apply]

theorem ten_path_jets (d : Cubic) :
    ∃ (x v : Fin 10 → Normal) (s : Fin 10 → ℝ → Normal),
      Centre fiveTarget x ∧ ∀ i,
        (∀ u, fderiv ℝ slice (x i) u = nil d ↔ u = v i) ∧
        AnalyticAt ℝ (s i) 0 ∧ Branch (system d) (nil fiveTarget) 0 (x i) (s i) ∧
        HasDerivAt (fun t => (s i t).1) (v i).1 0 := by
  have c := centres_in_order numberFive
  have sol (i : Fin 10) : system d (0,pointFive (numberFive i)) = nil fiveTarget := by
    change slice ((pointFive ∘ numberFive) i) - (0 : ℝ) • nil d = nil fiveTarget
    rw [zero_smul, sub_zero, c.roots]
  choose s an br using fun i => analytic_branch (system_smooth d).contDiffAt.analyticAt
    (regular_system (c.regular i)) (sol i)
  refine ⟨pointFive ∘ numberFive, actualVelocity d ∘ numberFive, s, c, fun i => ?_⟩
  have eq := (velocity_iff d (numberFive i) (actualVelocity d (numberFive i))).mpr rfl
  exact ⟨velocity_iff d (numberFive i), an i, br i, speed (c.regular i) eq (an i) (br i)⟩

#print axioms strict_slice_regular
#print axioms actual_five_centres
#print axioms velocity_iff
#print axioms ten_path_jets

end
end StructureCompetition.Physical45.Radial.FiveReduction
