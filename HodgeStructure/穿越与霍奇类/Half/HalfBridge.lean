import HalfThree

noncomputable section
open Finset StructureCompetition Module LogRank LogRank.RealMenu SupportChoice
namespace HalfTest

variable {ι X J : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
variable (g : X → ι → Bool) {i j k l : ι} (e : Apart i j k l)
    {q : ℕ} (hq : Fintype.card ι = q+1)
    (hg : ∀ s : Finset ι, ∃ x, ∀ t, g x t = true ↔ t ∈ s)

include e hq hg in
theorem table {r : ℕ} (hr : 1 ≤ r) : freeMenuError g q r = profile r := by
  classical
  unfold profile
  split
  · subst r
    refine le_antisymm ?_ (singleLower g (by omega) hg)
    obtain ⟨a,ha⟩ := equalPair e.1 hq
    refine realCover g (singleton_nonempty a) (by simp) ?_
    exact fun s => ⟨a,mem_singleton_self a,_,ha _ rfl,midpoint s⟩
  split
  · subst r
    exact twoExact g e hq hg
  exact le_antisymm ((W_antitone _ (targets_compact g) (targets_nonempty g)
    (by decide : 1 ≤ 3) (by omega : 3 ≤ r)).trans (threeUpper g e hq))
    (freeMenu_nonneg g _ hr)

include e hq hg in
theorem bridge [Nonempty J] [TopologicalSpace J] (U : J → Submodule ℂ (V ι))
    (hu : Upper U) (hf : (Set.range U).Finite)
    (hp : ∀ a, Proper (rows U a)) (h2 : Pair (rows U)) (h3 : Triple (rows U))
    {r : ℕ} (hr : 1 ≤ r) :
    W_R (out U) (cube ι) r = freeMenuError g q r ∧
    W_M (out U) (cube ι) r = freeMenuError g q r ∧
    ∀ (D : Type) [TopologicalSpace D] (p : D → Pts U),
      Continuous p → Function.Surjective p →
      (Nonempty (ConnectedComponents (robustLocus (out U ∘ p))) →
         freeMenuError g q r ≤ W_R (out U ∘ p) (cube ι) r) ∧
      (Nonempty (ConnectedComponents (stableCore (out U ∘ p))) →
         freeMenuError g q r ≤ W_M (out U ∘ p) (cube ι) r) := by
  rw [table g e hq hg hr]
  exact intrinsic U hu hf hp h2 h3 hr

theorem fullNineteen (r : ℕ) (hr : 1 ≤ r) :
    freeMenuError (fun (s : Finset (Fin 19)) (i : Fin 19) => decide (i ∈ s)) 18 r =
      profile r := by
  refine table _ (show Apart (0 : Fin 19) 1 2 3 by unfold Apart; decide) (by simp) ?_ hr
  exact fun s => ⟨s,by simp⟩

end HalfTest
