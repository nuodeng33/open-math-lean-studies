import BalanceMatch

namespace JointSlope
open Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}


omit [Fintype I] in
theorem limitBound {x y k : ℝ} (h : ∀ c : ℝ, 0<c → x+c*y ≤ c*k) : x ≤ 0 := by
  by_contra! hx
  let d := x/(1+|k-y|)
  have hd : 0 < d := by unfold d; positivity
  have he : d * (1+|k-y|) = x := div_mul_cancel₀ _ (by positivity)
  linarith [h d hd,mul_le_mul_of_nonneg_left (le_abs_self (k-y)) hd.le]

variable [Nontrivial I]

theorem near (hd : twoLayers E) (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    (hm : ∀ c : ℝ, 0<c → stable E (fun i => w i*(s i+c*u i)))
    (hu : ∀ i j, E i j → t i=t j ∨ s i=s j) :
    (∑ i, w i * (s i * t i)) ≤ 0 := by
  let v : I × I → ℝ := fun p => (t p.1-t p.2)*(u p.1-u p.2)
  let k := ∑ p : I × I, |v p|
  have hk : 0 ≤ k := sum_nonneg fun _ _ => abs_nonneg _
  have hv (i j : I) : (t i-t j)*(u i-u j) ≤ k :=
    (le_abs_self (v (i,j))).trans
      (single_le_sum (f:=fun p => |v p|) (fun _ _ => abs_nonneg _) (mem_univ (i,j)))
  apply limitBound (y:=∑ i, w i * (u i*t i)) (k:=k)
  intro c hc
  let z (i : I) := s i+c*u i
  have hs := hm c hc
  have hp : bipolar E z := signs hd hw hs
  have hb (i j : I) (h : E i j) : bond z (fun k => z k*t k) i j ≤ c*k := by
    obtain ⟨hi,hj⟩ := hp.2 _ _ h
    rw [productBond]
    have ho := mul_nonneg hc.le hk
    have hdif := sub_pos.mpr (lt_trans hj hi)
    rcases hu i j h with he | he
    · simpa [he] using ho
    by_cases hq : t i-t j ≤ 0
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hq (mul_pos hi (neg_pos.mpr hj)).le)
        hdif.le) ho
    have hs' : z i-z j = c*(u i-u j) := by unfold z; rw [he]; ring
    calc
      _ ≤ (t i-t j)*(z i-z j) := by
        rw [div_le_iff₀ hdif,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (le_of_not_ge hq)
        nlinarith [sq_nonneg (z i),sq_nonneg (z j),mul_neg_of_pos_of_neg hi hj]
      _ = c*((t i-t j)*(u i-u j)) := by rw [hs']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hv _ _) hc.le
  have hn := below hp h1 hs hb
  calc
    _ = ∑ i, w i * (z i*t i) := by
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold z
      ring
    _ ≤ _ := hn

theorem orthogonal (hd : twoLayers E) (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    (hm : ∀ c : ℝ, 0<c → stable E (fun i => w i*(s i+c*u i)))
    (hu : ∀ i j, E i j → t i=t j ∨ s i=s j) :
    (∑ i, w i * (s i*t i)) = 0 := by
  have hu' : ∀ i j, E i j → -t i = -t j ∨ s i = s j :=
    fun i j h => (hu _ _ h).imp_left (congrArg Neg.neg)
  have h := near (t:=fun i => -t i) hd hw h1 hm hu'
  simp only [mul_neg,sum_neg_distrib,neg_nonpos] at h
  exact le_antisymm (near hd hw h1 hm hu) h

end
end JointSlope
