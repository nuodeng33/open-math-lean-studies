module

public import RankCompetition.NR01.TransferLive

/-! Restrict a family of lift vertices to its linear span and
discard identically zero coordinates. At each vertex the remaining
active coordinates together with the mass are injective. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts
open RankCompetition.NR01.Odd Odd.Slice

variable {n r : ℕ} [NeZero n] {p : Pair n r}
  (e : Fin n → LiftVertices p) (W : Finset (Fin n))

lemma subset_space (hn : 3 ≤ n) : hull (fun j => (e j).val) W ≤ p.space := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,_,rfl⟩
  exact ((p.normalized hn _).mp (e j).property.1.1).1

lemma absent {i} (h : i ∉ labels (fun j => (e j).val) W)
    {u} (hu : u ∈ hull (fun j => (e j).val) W) : u i = 0 := by
  have he : hull (fun j => (e j).val) W ≤
      LinearMap.ker (LinearMap.proj i : (Fin r → ℝ) →ₗ[ℝ] ℝ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change (e j).val i = 0
    by_contra hz
    exact h (mem_filter.mpr ⟨mem_univ _,j,hj,hz⟩)
  exact he hu

lemma rank_coordinates (hn : 3 ≤ n) (j : Fin n) :
    dim (fun a => (e a).val) W ≤ (vanishing (fun a => (e a).val) W j).card + 1 := by
  let F := fun a => (e a).val
  let U := hull F W
  let T := vanishing F W j
  let f := ((evalOn _ T).prod p.mass).comp U.subtype
  have hi : Function.Injective f := by
    intro a b he
    have ha : a.val - b.val ∈ hull F W := U.sub_mem a.property b.property
    have hz : f (a-b) = 0 := by rw [map_sub,he,sub_self]
    have hm := congrArg Prod.snd hz
    have ht := congrArg Prod.fst hz
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply (e j).property.2
    · exact (p.dir_iff _).mpr ⟨subset_space e W hn ha,hm⟩
    intro i hi
    by_cases h : i ∈ labels F W
    · have hu : i ∈ T := mem_filter.mpr ⟨h,mem_active.mp hi⟩
      exact congrFun ht ⟨i,hu⟩
    exact absent e W h ha
  have hp := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_prod,finrank_pi,Fintype.card_coe,Module.finrank_self] at hp
  exact hp

end RankCompetition.NR01.Transfer.SpanCuts
