module

public import RankCompetition.TR05.GroupMinors

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset StructureCompetition.RealProjection

namespace RankCompetition.TR05.Fan

variable {L I : Type} [Fintype I]

def Spark (g : L → I → ℝ) [Fintype L] : Prop :=
  ∀ (s : Finset I), s.card ≤ Fintype.card L →
    ∀ z : I → ℝ, (∀ i, i ∉ s → z i = 0) →
      (∀ l, ∑ i, g l i * z i = 0) → z = 0

private def cols (s : Finset I) (g : L → I → ℝ) : (s → ℝ) →ₗ[ℝ] (L → ℝ) where
  toFun z l := ∑ i : s, g l i * z i
  map_add' x y := by ext; simp [mul_add, sum_add_distrib]
  map_smul' a x := by ext; simp [mul_left_comm a, mul_sum]

theorem spark (L I : Type) [Fintype L] [Fintype I] :
    ∃ g : L → I → ℝ, Spark g := by
  let S := univ.filter fun s : Finset I => s.card ≤ Fintype.card L
  have gen : Group.General (fun g : L → I → ℝ =>
      ∀ s ∈ S, Function.Injective (cols s g)) := by
    refine Group.General.all S (P := fun s g => Function.Injective (cols s g)) ?_
    intro s hs
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card s ≤ Fintype.card L by
        rw [Fintype.card_coe]
        exact (mem_filter.mp hs).2)
    let a (l : L) (i : I) : ℝ := if hi : i ∈ s then if e ⟨i, hi⟩ = l then 1 else 0 else 0
    refine Group.general_injective (cols s) ?_ (a := a) ?_
    · intro z
      apply Group.poly_pi
      intro l
      refine IsPoly.sum (univ : Finset s)
        (z := fun i (g : L → I → ℝ) => g l i.val * z i) ?_
      intro i _
      let p : (L → I → ℝ) →ₗ[ℝ] (I → ℝ) := LinearMap.proj l
      let q : (I → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i.val
      exact (IsPoly.linear (q.comp p)).mul (IsPoly.const (z i))
    · intro x y h
      funext i
      simpa [cols, a, Function.Embedding.apply_eq_iff_eq] using congrFun h (e i)
  obtain ⟨g, hg⟩ := gen.some
  refine ⟨g, fun s hs z hz h => ?_⟩
  have he : cols s g (fun i => z i.val) = 0 := by
    funext l
    change ∑ i : s, g l i.val * z i.val = 0
    rw [Finset.sum_coe_sort s (fun i => g l i * z i), ← h l]
    exact sum_subset (subset_univ s) fun i _ hi => by rw [hz i hi, mul_zero]
  have zero := hg s (mem_filter.mpr ⟨mem_univ _, hs⟩) (he.trans (map_zero _).symm)
  funext i
  by_cases hi : i ∈ s
  · exact congrFun zero ⟨i, hi⟩
  · exact hz i hi

end RankCompetition.TR05.Fan
