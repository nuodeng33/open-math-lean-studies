module

public import RankCompetition.NR01.OddShelling

/-!
An arbitrary objective on a bounded simple slice attains a vertex minimum. The reduced costs form a nonnegative vector supported on the active coordinates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}
    {D : Points W b → I → I → ℝ} {u v x : I → ℝ}

theorem dot_swap (x y : I → ℝ) : weight x y = weight y x := by
  simp only [weight_apply, mul_comm]

theorem dot_nn (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) : 0 ≤ weight u v := by
  rw [weight_apply]
  exact sum_nonneg (fun i _ => mul_nonneg (hu i) (hv i))

theorem dot_pos (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 ≤ v i) (hn : v ≠ 0) :
    0 < weight u v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  rw [weight_apply]
  exact sum_pos' (fun k _ => mul_nonneg (hu k).le (hv k))
    ⟨i,mem_univ _,mul_pos (hu i) ((hv i).lt_of_ne (Ne.symm hi))⟩

def charges (D : Points W b → I → I → ℝ) (x : Points W b) (v : I → ℝ) (j : I) :=
  if j ∈ active x.val then weight v (D x j) else 0

theorem charges_nn (hd : Directions D) (hw : NoRay W) (z : Points W b)
    (h : ∀ x : Points W b, weight v z.val ≤ weight v x.val) (j : I) :
    0 ≤ charges D z v j := by
  unfold charges
  split
  · rename_i hj
    obtain ⟨x,t,ht,hx,_⟩ := hd.pivot hw z hj
    have he := h x
    rw [hx,map_add,map_smul,smul_eq_mul,le_add_iff_nonneg_right] at he
    exact nonneg_of_mul_nonneg_right he ht
  exact le_rfl

theorem charges_eq (hd : Directions D) (z : Points W b) (hy : x - b ∈ W) :
    weight (charges D z v) x = weight v x - weight v z.val := by
  have hf : x - z.val = ∑ j ∈ active z.val, x j • D z j := by
    apply sub_eq_zero.mp
    apply z.property.2 _ (W.sub_mem (diff_mem hy z.property.1.1)
      (W.sum_mem fun j hj => W.smul_mem _ (hd z j hj).1))
    intro i hi
    rw [Pi.sub_apply, Finset.sum_apply,Finset.sum_eq_single_of_mem i hi]
    · simp [mem_active.mp hi,(hd z i hi).2.1]
    intro j hj hji
    simp [(hd z j hj).2.2 i hi hji.symm]
  rw [← map_sub,hf,map_sum,weight_apply]
  simp only [charges,ite_mul,zero_mul, ← sum_filter,map_smul,smul_eq_mul]
  rw [filter_mem_eq_inter,univ_inter]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem choose_minimum (hg : Generic W b) (hw : NoRay W)
    (hy : Feasible W b x) (v : I → ℝ) :
    ∃ z : Points W b, ∃ w : I → ℝ, (∀ j, 0 ≤ w j) ∧
      weight w z.val = 0 ∧ weight v z.val ≤ weight v x ∧
      ∀ y, y - b ∈ W → weight w y = weight v y - weight v z.val := by
  obtain ⟨u,_⟩ := vertex_above hy
  obtain ⟨z,_,hz⟩ := univ.exists_min_image
    (fun t : Points W b => weight v t.val) ⟨u,mem_univ _⟩
  obtain ⟨D,hD⟩ := hg.directions
  have hn := charges_nn hD hw z (v:=v) (fun t => hz t (mem_univ _))
  refine ⟨z,charges D z v,hn,?_,?_,fun _ h => charges_eq hD z h⟩
  · rw [charges_eq hD z z.property.1.1,sub_self]
  have he := dot_nn hn hy.2
  rwa [charges_eq hD z hy.1,sub_nonneg] at he

end RankCompetition.NR01.Gale.Flag
