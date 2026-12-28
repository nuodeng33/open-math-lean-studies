module

public import StructureCompetition.PencilSelection.UsableGraph

/-!
# A semialgebraic comparison factor from the two raw coefficient vectors

PAIR-OBSTRUCTION.md (8). Quantify only over the finite trial
window and real thresholds. The total price graph includes its
value on the empty feasible set, which cannot occur at a guarded
weak pair.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection

theorem semi_comparison_cost : Semi (fun z : TrialSpace × ℝ => ComparisonCost z.1 z.2) := by
  let E := (TrialSpace × ℝ) × TrialSpace
  have hx : PMap (fun u : E => u.1.1) := PMap.fst.comp PMap.fst
  have hy : PMap (fun u : E => u.2) := PMap.snd
  have hc : SMap (fun u : E => u.1.2) := smap_poly (PMap.snd.comp PMap.fst).scalar
  have hd : SMap (fun u : E => u.1.2*dist u.1.1 u.2) := by
    simp only [dist_eq_norm]
    exact hc.mul (smap_trial_norm.preimage (hx.sub hy))
  have ha := (smap_response.preimage hx).norm_response_le hd
  have hb := ((smap_response.preimage hx).sub (smap_response.preimage hy)).norm_response_le hd
  have hu : Semi (fun u : E => Usable (upper u.2) (lower u.2)) := semi_usable.preimage hy
  have hs : Semi (fun z : TrialSpace × ℝ => 1 ≤ z.2) :=
    (IsPoly.const 1).le PMap.snd.scalar
  refine (hs.and (ha.or (hu.and hb)).forall_vector).congr ?_
  intro z
  simp only [ComparisonCost,dist_eq_norm]

theorem price_iff (x : TrialSpace) (c : ℝ) :
    comparisonPrice x = c ↔
      ((¬ ∃ d, ComparisonCost x d) ∧ c = 0) ∨
      (ComparisonCost x c ∧ ∀ d, ComparisonCost x d → c ≤ d) := by
  by_cases h : ∃ d, ComparisonCost x d
  · obtain ⟨d,hd⟩ := h
    have he : ComparisonCost x (comparisonPrice x) :=
      (comparison_closed x).csInf_mem ⟨d,hd⟩ (comparison_lower x)
    refine ⟨?_,?_⟩
    · rintro rfl
      exact Or.inr ⟨he,fun _ hu => hu.price⟩
    rintro (⟨hn,_⟩|⟨hc,hmin⟩)
    · exact (hn ⟨d,hd⟩).elim
    exact le_antisymm hc.price (hmin _ he)
  have hz : {d | ComparisonCost x d} = ∅ := Set.eq_empty_of_forall_notMem
    (fun d hd => h ⟨d,hd⟩)
  rw [comparisonPrice,hz,Real.sInf_empty]
  exact ⟨fun he => Or.inl ⟨h,he.symm⟩,fun he =>
    he.elim (fun hh => hh.2.symm) (fun hh => (h ⟨c,hh.1⟩).elim)⟩

theorem smap_comparison_price : SMap comparisonPrice := by
  have hx : PMap (fun z : (TrialSpace × ℝ) × ℝ => z.1.1) := PMap.fst.comp PMap.fst
  have hp : Semi (fun z : (TrialSpace × ℝ) × ℝ => ComparisonCost z.1.1 z.2) :=
    semi_comparison_cost.preimage (hx.prod PMap.snd)
  have he : Semi (fun z : (TrialSpace × ℝ) × ℝ => z.1.2 ≤ z.2) :=
    (PMap.snd.comp PMap.fst).scalar.le PMap.snd.scalar
  have hz : Semi (fun z : TrialSpace × ℝ => z.2 = 0) := PMap.snd.scalar.zero
  exact ((hp.exists_real.neg.and hz).or (semi_comparison_cost.and (hp.imp he).forall_real)).congr
    (fun z => (price_iff z.1 z.2).symm)

theorem smap_comparison_factor : SMap comparisonFactor :=
  (smap_poly (IsPoly.const 65)).mul smap_comparison_price

theorem semi_guarded : Semi GuardedTrial := semi_strip.and semi_usable

theorem simultaneous_comparison :
    SMap comparisonFactor ∧
    (∀ Q : RawPencil, 0 < comparisonFactor (packed Q.f Q.g) ∧ ∀ z ∈ Q.old,
      Metric.infDist (coefficients (Q.f*Q.g+z)) ordinaryImage ≤
      comparisonFactor (packed Q.f Q.g)*(1+‖coefficients z‖)*rho24 Q.f Q.g) ∧
    (∀ S : Set TrialSpace, IsCompact S → (∀ x ∈ S, GuardedTrial x) →
      ∃ C : ℝ, ∀ x ∈ S, 0 < comparisonFactor x ∧ comparisonFactor x ≤ C) :=
  ⟨smap_comparison_factor,fun Q => ⟨Q.guarded.price_pos,fun _ => Q.comparison⟩,
    fun _ => comparison_compact⟩

end
end StructureCompetition.PencilSelection
