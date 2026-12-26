module

public import PairBSmooth.Obstruction
public import MeanPair.Metric

/-! PAIR-CHARTS. A common compact Lipschitz constant controls all angles, including the projective boundary. -/
@[expose] public section
namespace MultiplicationBudget.PairBSmooth
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open PairB PairBReal PairPrefix PairBBound PairLaurent Metric NNReal

variable {u : Ordinary} {G D : ℝ[X]} {K : Set Ordinary}

abbrev Euclidean := MeanPair.Coeff 20 × MeanPair.Coeff 12

def encode : Ordinary ≃L[ℝ] Euclidean := (MeanPair.asEuclidean 20).prodCongr (MeanPair.asEuclidean 12)
def jB (u : Ordinary) := infDist (encode u) (encode '' joint 20 12 Pair)

lemma joint_nonempty : (joint 20 12 Pair).Nonempty :=
  ⟨_,0,0,⟨_,Grow.start.pad (by decide),Submodule.zero_mem _,Submodule.zero_mem _⟩,
    by simp,by simp,rfl⟩

lemma near_bound (hK : IsCompact K) (hs : ∀ u ∈ K, regular u) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ y ∈ K, y ∈ joint 20 12 Pair → eta x ≤ L*dist x y := by
  have h : LocallyLipschitzOn (K ×ˢ circle) obstruction := by
    intro v hv
    obtain ⟨l,T,ht,hl⟩ := (smooth_obstruction (v := v) (hs _ hv.1)).exists_lipschitzOnWith
    exact ⟨l,T,mem_nhdsWithin_of_mem_nhds ht,hl⟩
  obtain ⟨L,hL⟩ := h.exists_lipschitzOnWith_of_compact (hK.prod circle_compact)
  refine ⟨4*(L:ℝ),by positivity,?_⟩
  intro x hx y hy hj
  obtain ⟨v,hv⟩ := true_zero hj (hs y hy)
  have he := hL.dist_le_mul (x,v.1) ⟨hx,v.property⟩ (y,v.1) ⟨hy,v.property⟩
  rw [hv,dist_zero_right,Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at he
  exact (obstruction_formula x v).trans
    ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans_eq (mul_assoc ..).symm)

lemma uniform (hK : IsCompact K) (hs : ∀ u ∈ K, regular u) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ K, ∀ y ∈ joint 20 12 Pair, eta x ≤ L*dist x y := by
  obtain ⟨δ,pos,small⟩ := hK.exists_cthickening_subset_open regular_open
    (show K ⊆ {z | regular z} from hs)
  obtain ⟨l,_,bound⟩ := near_bound (K := cthickening δ K) hK.cthickening small
  obtain ⟨v⟩ := (inferInstance : Nonempty Angle)
  have hc : ContinuousOn (fun z => obstruction (z,v.1)) K :=
    fun x hx => ((smooth_obstruction (v := (x,v.1)) (hs x hx)).continuousAt.comp
      (f := fun z => (z,v.1)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  let L := max 1 (max l (4*B/δ))
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨L,hL,?_⟩
  intro x hx y hy
  by_cases hd : dist x y ≤ δ
  · have hx' := mem_cthickening_of_dist_le x x δ K hx (by rw [dist_self];exact pos.le)
    have hy' := mem_cthickening_of_dist_le y x δ K hx (by rw [dist_comm];exact hd)
    have h₁ : l ≤ L := le_trans (le_max_left ..) (le_max_right ..)
    exact (bound _ hx' _ hy' hy).trans (mul_le_mul_of_nonneg_right h₁ dist_nonneg)
  have h₂ : 4*B/δ ≤ L := le_trans (le_max_right ..) (le_max_right ..)
  exact (obstruction_formula x v).trans
    ((mul_le_mul_of_nonneg_left (hB x hx) (by norm_num : (0:ℝ) ≤ 4)).trans
      (((div_le_iff₀ pos).mp h₂).trans (mul_le_mul_of_nonneg_left (le_of_not_ge hd) hL.le)))

theorem lower_bound (hK : IsCompact K) (hs : ∀ u ∈ K, regular u) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c*eta x ≤ jB x := by
  obtain ⟨L,hL,h⟩ := uniform hK hs
  let k := ‖encode.symm.toContinuousLinearMap‖+1
  have hk : 0 < k := by unfold k;positivity
  refine ⟨(L*k)⁻¹,by positivity,?_⟩
  intro x hx
  have hj : infDist x (joint 20 12 Pair) ≤ k*jB x := by
    simpa [k,jB,Set.image_image] using MeanPair.transfer encode.symm
      (joint_nonempty.image encode) (encode x)
  rw [inv_mul_le_iff₀ (mul_pos hL hk),mul_assoc]
  have he : L⁻¹*eta x ≤ infDist x (joint 20 12 Pair) :=
    (le_infDist joint_nonempty).mpr (fun y hy => (inv_mul_le_iff₀ hL).mpr (h x hx y hy))
  exact (inv_mul_le_iff₀ hL).mp (he.trans hj)

end
end MultiplicationBudget.PairBSmooth
