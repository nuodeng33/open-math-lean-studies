import ParityJac
noncomputable section
namespace MAIS.CoinLine.Parity.Frozen
open Mixed Chamber Finset Filter
open scoped Topology RealInnerProductSpace

variable (η : ℝ) (M : Finset Site)

theorem symmetric {S : State} (h0 : a S = 0) (U V : State) :
    ⟪coords 1 (D η M S U),coords 1 V⟫ =
      ⟪coords 1 U,coords 1 (D η M S V)⟫ := by
  simp only [D_eq,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.sum_apply,map_add,map_sum,inner_add_left,inner_add_right,
    sum_inner,inner_sum]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro i _
  rw [real_inner_comm _ (coords 1 U),form η M h0,form η M h0]
  split <;> ring

def T (S : State) := 1 + ∑ i : Site, g (u S) i ^ 2
def vec (S : State) : State := fun _ => (1,0,-T S,T S)

theorem gain {η : ℝ} (he : 0 < η) {S : State} (h0 : a S = 0) (i : Site)
    (hi : i ∈ M) :
    0 < ⟪coords 1 (B η M S i (vec S)),coords 1 (vec S)⟫ := by
  rw [form η M h0,if_pos hi]
  apply mul_pos (mul_pos he (weight_pos input.2.2.1 input.2.2.2.1.le i))
  have hm : g (u S) i^2 < T S := by
    unfold T
    exact lt_of_le_of_lt (single_le_sum (f:=fun k : Site => g (u S) k ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ i))
      (lt_add_of_pos_left _ (by norm_num))
  have ht := lt_of_le_of_lt (sq_nonneg (g (u S) i)) hm
  have hgate : g (u (vec S)) i = T S * ((c i : ℝ) - p i) := by
    simp only [g,gate,u,vec,x]
    ring
  rw [hgate,show a (vec S) = 1 by rfl]
  have hg : (1:ℝ) ≤ label i * ((c i:ℝ)-p i) := by
    unfold label
    rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h|h
    · rw [if_pos h,one_mul]
      linarith [show (p i:ℝ)+1 ≤ c i by exact_mod_cast h]
    · rw [if_neg h.not_gt,neg_one_mul]
      linarith [show (c i:ℝ)+1 ≤ p i by exact_mod_cast h]
  linarith [mul_le_mul_of_nonneg_left hg ht.le]

theorem excess {η : ℝ} (he : 0 < η) (hm : M.Nonempty)
    {S : State} (h0 : a S = 0) :
    ⟪coords 1 (vec S),coords 1 (vec S)⟫ < ⟪coords 1 (vec S),coords 1 (D η M S (vec S))⟫ := by
  rw [← symmetric η M h0]
  simp only [D_eq, ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.sum_apply,map_add,map_sum,inner_add_left,sum_inner,
    lt_add_iff_pos_right]
  obtain ⟨i,hi⟩ := hm
  apply sum_pos' _ ⟨i,mem_univ _,gain M he h0 i hi⟩
  intro j _
  by_cases hj : j ∈ M
  · exact (gain M he h0 j hj).le
  · rw [form η M h0,if_neg hj]

def flat (z : Flat 1) := coords 1 (F η M ((coords 1).symm z))

theorem unstable {η : ℝ} (he : 0 < η) (hm : M.Nonempty)
    {S : State} (h0 : a S = 0) :
    Cone.unstable (flat η M) (coords 1 S) := by
  let C := (coords 1).toContinuousLinearMap
  let R := (coords 1).symm.toContinuousLinearMap
  have hd : HasStrictFDerivAt (F η M) (D η M S) (R (coords 1 S)) := by
    simp only [R,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
    exact (Smooth.batch_analytic (margin_analytic x label (K M)) (action x label (weight eps) η (K M)) S
      (Set.mem_univ _)).hasStrictFDerivAt
  have h' : HasStrictFDerivAt (flat η M) (C.comp ((D η M S).comp R)) (coords 1 S) :=
    C.hasStrictFDerivAt.comp _ (hd.comp _ R.hasStrictFDerivAt)
  refine ⟨_,h',?_,coords 1 (vec S),?_⟩
  · intro x y
    obtain ⟨U,rfl⟩ := (coords 1).surjective x
    obtain ⟨V,rfl⟩ := (coords 1).surjective y
    simpa [C,R] using (symmetric η M h0 U V)
  · simpa [C,R] using excess M he hm h0

end MAIS.CoinLine.Parity.Frozen
