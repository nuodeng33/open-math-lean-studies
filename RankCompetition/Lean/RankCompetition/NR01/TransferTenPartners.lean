module

public import RankCompetition.NR01.TransferTenRebuild
public import RankCompetition.NR01.TransferTenOrder

/-! A label seen below the cut and also above it must meet the
cutting facet. The proof uses a last vertex on the lower
part of that label face. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

namespace Deletion
variable (R : Deletion W b a)

lemma below_on {j : Fin 9} (hj : {j} ∈ lower R.below 1) :
    ∃ y ∈ R.minus, j ∈ active y.val := by
  obtain ⟨_,X,hX,hj'⟩ := mem_lower.mp hj
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hX
  exact ⟨y,hy,singleton_subset_iff.mp hj'⟩

lemma above_on (H : Input W b) (hn : 39 ≤ Fintype.card (Points W b)) (j : Fin 9) :
    ∃ y ∉ R.minus, j ∈ active y.val := by
  have hf : num W b 1 = (Fintype.card (Fin 10)).choose 1 := by
    rw [Fintype.card_fin,Nat.choose_one_right]
    exact (counts H.gen H.ray H.dim hn).1
  obtain ⟨x,hx⟩ := faces_full hf (card_singleton (a.succAbove j))
  suffices h : ∃ z : Points W b, a ∉ active z.val ∧ a.succAbove j ∈ active z.val by
    obtain ⟨z,hz,hz'⟩ := h
    obtain ⟨y,hy,he⟩ := R.retained z hz
    rw [he] at hz'
    exact ⟨y,hy,Fin.succAbove_right_injective.mem_finset_image.mp hz'⟩
  by_cases h : a ∈ active x.val
  · obtain ⟨D,hD⟩ := H.gen.directions
    obtain ⟨z,_,_,_,hz,hk,_⟩ := hD.pivot H.ray x h
    exact ⟨z,hz,hk _ (singleton_subset_iff.mp hx) (a.succAbove_ne _)⟩
  exact ⟨x,h,singleton_subset_iff.mp hx⟩

lemma across {j : Fin 9} (h₁ : ∃ x ∈ R.minus, j ∈ active x.val)
    (h₂ : ∃ y ∉ R.minus, j ∈ active y.val) :
    ∃ T ∈ rim R.below, j ∈ T := by
  obtain ⟨D,hD⟩ := R.gen.directions
  obtain ⟨f,hf,ho⟩ := R.order hD
  let K := R.minus.filter fun x => j ∈ active x.val
  obtain ⟨x,hx,hmin⟩ := K.exists_min_image (fun z => f z.val)
    (by obtain ⟨u,hu,hj⟩ := h₁; exact ⟨u,mem_filter.mpr ⟨hu,hj⟩⟩)
  obtain ⟨hx',hj⟩ := mem_filter.mp hx
  obtain ⟨y,hy,hy'⟩ := h₂
  have hne : x ≠ y := fun e => hy (e ▸ hx')
  have hnot : ¬ incoming D (-f) x ⊆ active y.val := by
    intro h
    have hz := hD.lt_of_incoming hf.neg hne h
    rw [LinearMap.neg_apply,LinearMap.neg_apply,neg_lt_neg_iff] at hz
    exact (ho x hx' y hy).not_ge hz.le
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hnot
  obtain ⟨ha,hd⟩ := mem_filter.mp hi
  have hji : j ≠ i := fun e => hi' (e ▸ hy')
  have hi'' : f (D x i) < 0 := neg_pos.mp hd
  obtain ⟨u,t,ht,he,hu,hk,_⟩ := hD.pivot R.ray x ha
  have hnu : u ∉ R.minus := by
    intro h
    have hl := hmin u (mem_filter.mpr ⟨h,hk j hj hji⟩)
    rw [he,map_add,map_smul,smul_eq_mul] at hl
    exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hi'')).not_ge hl
  let T := (active x.val).erase i
  have hc : T.card = 4 := by unfold T;rw [card_erase_of_mem ha,R.cardinal]
  have hp : 0 < (hits R.below T).card :=
    card_pos.mpr ⟨_,mem_hits.mpr ⟨(R.mem_below x).mpr hx',erase_subset _ _⟩⟩
  have hq : 0 < (hits R.above T).card :=
    card_pos.mpr ⟨_,mem_hits.mpr ⟨(R.mem_above u).mpr hnu,fun _ h =>
      hk _ (mem_erase.mp h).2 (mem_erase.mp h).1⟩⟩
  have hh := hits_add R.separate T
  rw [R.partition] at hh
  have hr := ridge_two R.gen R.ray R.dim hc (by omega)
  exact ⟨T,mem_rim.mpr ⟨hc,by omega⟩,mem_erase.mpr ⟨hji,hj⟩⟩

end Deletion

end RankCompetition.NR01.Odd.Ten.CapGeometry
