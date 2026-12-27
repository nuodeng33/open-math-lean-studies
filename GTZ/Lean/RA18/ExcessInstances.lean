module

public import StructureCompetition.StableCore.CoreEquivalence

public import RA18.ExcessBoundary
public import RA18.ExcessSimplex
public import RA18.CubicCounts
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! An unconditional six-label theorem at the true threshold, including both possible outcomes of the all-row-count problem. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open StructureCompetition
open scoped Classical Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {s : ℕ}

open Simplex

theorem Simplex.minimum (hr : 1 ≤ r) (hs : 1 ≤ s) (h : Weighted r) :
    Minimum (rows r s) (mass r s) := by
  refine ⟨full r s,positive hs,loss_all hr hs,?_⟩
  intro κ _ H u hi hu ho
  rw [total r hs]
  by_contra! ht
  exact (failing_iff.mp ⟨hr,_,ht,threshold_of_lost hi hu ho⟩).2 h

theorem at_simplex (hr : 2 ≤ r) (hs : 2 ≤ s) (h : Weighted r) :
    r+s < (tightSets (Simplex.rows r s) (Simplex.mass r s)).card ∧
    NearCompetition (Simplex.rows r s) (Simplex.mass r s) := by
  have hs' : 1 ≤ s := by omega
  have hh := endpoint (Simplex.minimum (by omega : 1 ≤ r) hs' h) hr
    (by rw [Fintype.card_fin];omega) (Simplex.total r hs').le
  rwa [Fintype.card_fin] at hh

theorem rank_two (hs : 2 ≤ s) :
    2+s < (tightSets (Simplex.rows 2 s) (Simplex.mass 2 s)).card ∧
    NearCompetition (Simplex.rows 2 s) (Simplex.mass 2 s) :=
  at_simplex (by decide) hs weighted_two

theorem three_minimum :
    ∃ (A : Frame 6 3) (w : Fin 6 → ℝ),
      Minimum A w ∧ (∑ i, w i) ≤ 1 := by
  by_cases h : Weighted 3
  · exact ⟨rows 3 3,mass 3 3,Simplex.minimum (by decide : 1 ≤ 3)
      (by decide : 1 ≤ 3) h,(total 3 (by decide : 1 ≤ 3)).le⟩
  obtain ⟨r,n,C,v,he⟩ := minimum_exists (fun h' =>
    h (weighted_of_original h' (by decide : 1 ≤ 3)))
  have hu : r = 3 := by
    have hr := he.rank
    by_contra hn
    exact h (he.smaller 3 (by decide) (by omega))
  subst r
  have hn := he.six
  subst n
  exact ⟨C,v,he.minimum,he.budget.le⟩

theorem six_competition :
    ∃ (A : Frame 6 3) (w : Fin 6 → ℝ),
      Minimum A w ∧ (∑ i, w i) ≤ 1 ∧
      ((∑ i, w i) = 1 ↔ ∀ n : ℕ, 3 < n → Claim n 3) ∧
      7 ≤ (tightSets A w).card ∧ NearCompetition A w := by
  obtain ⟨H,v,hm,hb⟩ := three_minimum
  obtain ⟨he,hc⟩ := endpoint hm (by decide) (by decide) hb
  rw [Fintype.card_fin] at he
  refine ⟨H,v,hm,hb,?_,by omega,hc⟩
  have hw : Weighted 3 ↔ ∀ n : ℕ, 3 < n → Claim n 3 := by
    refine ⟨fun h n hn => uniform_claim (by decide) hn (Or.inl h),fun h => ?_⟩
    by_contra hf
    obtain ⟨n,hn,hf'⟩ := Cubic.original_rank_three.mpr (Cubic.failure_iff_rat.mp hf)
    exact hf' (h n hn)
  rw [← hw]
  constructor
  · intro h
    by_contra hn
    obtain ⟨_,_,hh,n,B,b,hB,hpos,hfail,rfl⟩ := (failing_iff (r := 3)).mpr ⟨by decide,hn⟩
    exact h.not_lt ((hm.least B b hB hpos hfail).trans_lt hh)
  intro h
  refine le_antisymm hb (le_of_not_gt fun hn => ?_)
  exact (failing_iff.mp ⟨by decide,_,hn,threshold_of_lost hm.full hm.pos hm.lost⟩).2 h

end RA18.Weight.Excess
