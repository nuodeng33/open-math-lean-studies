module

public import StructureCompetition.StableCore.CoreEquivalence

public import RA18.ExcessCore
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The closed fixed-choice regions bound stable component errors from below, including infinite component families. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open StructureCompetition
open scoped Classical Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


def misses (K : Set (Space ι r)) (n : ℕ) : Prop :=
  ∀ T : Finset (Choice ι r), T.card ≤ n →
    ∃ d ∈ K, ∀ S ∈ T, d ∉ Region r S.val

variable {t : ℝ} {K : Set (Space ι r)} {j : ℕ}

theorem prices_positive [Nonempty (Choice ι r)] (hk : IsCompact K) (hne : K.Nonempty)
    (hl : misses K j) (hj : 1 ≤ j) :
    0 < W (fun S : Choice ι r => Region r S.val) K j := by
  by_contra! hp
  obtain ⟨U,_,hc,hs⟩ := (W_le_iff_closed_nbhd_cover _ hk hne hj 0).mp hp
  obtain ⟨d,hd,h⟩ := hl U hc
  obtain ⟨S,hS,he⟩ := Set.mem_iUnion₂.mp (hs hd)
  exact h _ hS (((closed_region S.val).mem_iff_infDist_zero (region_has S.val)).mpr
    (le_antisymm (by rwa [Set.mem_ofPred_eq,strategyErr_eq_infDist_S] at he) Metric.infDist_nonneg))

theorem all_zero (hb : below t ι r) (hk : IsCompact K) (hne : K.Nonempty)
    (hd : K ⊆ Domain ι r t) : W_inf_M (output ι r t) K = 0 := by
  refine le_antisymm ?_ (W_inf_nonneg _ hk hne)
  apply csSup_le (hne.image _)
  rintro _ ⟨d,hk',rfl⟩
  have he := all_stable hb (hd hk')
  obtain ⟨p,hp,rfl⟩ := he
  have hi : output ι r t p ∈ globalClosure
      (fun c => output ι r t '' stableComponentSet (output ι r t) c) := by
    unfold globalClosure
    rw [← Set.image_iUnion,iUnion_stableComponentSet]
    exact subset_closure (Set.mem_image_of_mem _ hp)
  exact le_trans (Metric.infDist_le_dist_of_mem hi) (dist_self _).le


theorem stable_lower (hb : below t ι r) (hk : IsCompact K) (hne : K.Nonempty)
    (hd : K ⊆ Domain ι r t) (hl : misses K j) (hj : 1 ≤ j) :
    0 < W_M (output ι r t) K j := by
  obtain ⟨d,h⟩ := hne
  obtain ⟨p,hp,_⟩ := all_stable hb (hd h)
  have : Nonempty (ConnectedComponents (stableCore (output ι r t))) :=
    ⟨ConnectedComponents.mk ⟨p,hp⟩⟩
  have : Nonempty (Choice ι r) := ⟨p.1⟩
  exact (prices_positive hk ⟨d,h⟩ hl hj).trans_le
    (W_le_of_domination (fun c => output ι r t '' stableComponentSet (output ι r t) c)
      (fun S : Choice ι r => Region r S.val) hk ⟨d,h⟩
      (fun c => (stableComponentSet_nonempty _ c).image _) one_label hj)

end RA18.Weight.Excess
