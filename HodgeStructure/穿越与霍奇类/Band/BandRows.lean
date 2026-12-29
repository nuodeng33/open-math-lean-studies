import BandWeights

noncomputable section
open Finset
namespace Band
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Indep (u : ι → κ → ℝ) : Prop :=
  ∀ x, (∀ k, avg x u k = 0) → ∀ i, x i = 0

theorem strictRows {G : ι → ι → ℝ} {E : ℝ}
    (hn : (Fintype.card ι : ℝ) * E ≤ 1)
    (hd : ∀ i, 1 - E < G i i) (hc : ∀ i j, i ≠ j → |G i j| ≤ E)
    (x : ι → ℝ) (hz : ∀ i, ∑ j, x j * G i j = 0) (k : ι) : x k = 0 := by
  classical
  by_contra h
  obtain ⟨i,_,hm⟩ := exists_max_image univ (fun i => |x i|) ⟨k,mem_univ k⟩
  have hi : 0 < |x i| := (abs_pos.mpr h).trans_le (hm k (mem_univ _))
  have hv : ∑ j ∈ univ.erase i, x j * G i j = -(x i * G i i) :=
    eq_neg_of_add_eq_zero_left ((sum_erase_add _ _ (mem_univ i)).trans (hz i))
  have hb : |x i| * (1-E) < |x i * G i i| := by
    rw [abs_mul]
    exact mul_lt_mul_of_pos_left ((hd i).trans_le (le_abs_self _)) hi
  have hu : |x i * G i i| ≤ ∑ _j ∈ univ.erase i, |x i| * E := by
    rw [← abs_neg (x i * G i i), ← hv]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    rw [abs_mul]
    exact mul_le_mul (hm j (mem_univ _)) (hc i j (ne_of_mem_erase hj).symm)
      (abs_nonneg _) hi.le
  have e : (∑ _j ∈ univ.erase i, |x i| * E) + |x i| * E ≤ |x i| := by
    rw [sum_erase_add _ (fun _ => |x i| * E) (mem_univ i), sum_const,
        card_univ, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hn hi.le]
  linarith

theorem dominant {u : ι → κ → ℝ} {E : ℝ}
    (hn : (Fintype.card ι : ℝ) * E ≤ 1)
    (hd : ∀ i, 1 - E < dot (u i) (u i))
    (hc : ∀ i j, i ≠ j → |dot (u i) (u j)| ≤ E) : Indep u := by
  intro x hx
  apply strictRows (G:= fun i j => dot (u i) (u j)) hn hd hc x
  intro i
  rw [← right_distribute]
  simp [dot,hx]

end Band
