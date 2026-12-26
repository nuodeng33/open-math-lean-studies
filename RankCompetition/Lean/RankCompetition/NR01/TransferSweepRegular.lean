module

public import RankCompetition.NR01.TransferLiftChart
public import RankCompetition.NR01.OddCounts

/-! A positive generic translation with at least as many vertices
as an arbitrary nonempty slice. The initial feasible point may
have vanishing coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Filter Topology
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers
open Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

lemma outer_generic (W : Submodule ℝ (I → ℝ)) {x : I → ℝ} (hp : ∀ i, 0 ≤ x i) :
    ∃ c, Generic W c ∧ (∀ i, 0 < c i) ∧ Preserves W x c := by
  let perturb := fun ε : ℝ => fun i => x i + ε
  have hh : Tendsto perturb (𝓝[>] 0) (𝓝 x) := by
    have hu : Continuous perturb := by unfold perturb;fun_prop
    have he : perturb 0 = x := funext (fun _ => add_zero _)
    simpa [he] using (hu.continuousAt (x := (0:ℝ))).continuousWithinAt
      (s := Set.Ioi (0:ℝ)) |>.tendsto
  have ht : ∀ᶠ c in 𝓝 x, Preserves W x c := by
    unfold Preserves
    rw [eventually_all]
    intro S
    rw [eventually_all]
    intro h
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun y => solve h y i) x :=
      ((continuous_apply i).comp (solve h).continuous_of_finiteDimensional).continuousAt
    have hpos : ∀ᶠ c in 𝓝 x, 0 < solve h x i → 0 < solve h c i := by
      rw [eventually_all]
      exact fun h' => continuousAt_const.eventually_lt hc h'
    have hneg : ∀ᶠ c in 𝓝 x, solve h x i < 0 → solve h c i < 0 := by
      rw [eventually_all]
      exact fun h' => hc.eventually_lt continuousAt_const h'
    exact hpos.and hneg
  obtain ⟨ε,hε,he⟩ := ((hh.eventually ht).and self_mem_nhdsWithin).exists
  have hε' (i) : 0 < perturb ε i := add_pos_of_nonneg_of_pos (hp i) he
  obtain ⟨c,hc,hp',hs⟩ := exists_generic W (perturb ε) hε'
  refine ⟨c,hc,hp',fun S h i => ⟨?_,?_⟩⟩
  · exact (hs S h i).1 ∘ (hε S h i).1
  · exact (hs S h i).2 ∘ (hε S h i).2

theorem generic_bound (x : Points W b) :
    ∃ c, Generic W c ∧ Fintype.card (Points W b) ≤ Fintype.card (Points W c) := by
  obtain ⟨c,hc,hp,hs⟩ := outer_generic W x.property.1.2
  obtain ⟨e,_⟩ := hs.embedding hc hp
  let f : Points W b → Points W x.val := fun y =>
    ⟨y.val,⟨diff_mem y.property.1.1 x.property.1.1,y.property.1.2⟩,y.property.2⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : Points W x.val => z.val) h)
  exact ⟨c,hc,(Fintype.card_le_of_injective f hf).trans (Fintype.card_le_of_embedding e)⟩

end RankCompetition.NR01.Transfer.Fibers
