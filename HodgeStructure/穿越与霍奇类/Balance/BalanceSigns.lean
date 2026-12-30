import BalanceStretch

namespace JointSlope
open Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}
variable {T : Type*} {a b : T → I}


def twoLayers (E : I → I → Prop) :=
  ∀ i j k, E i j → E j k → False

variable [Nontrivial I]
theorem negative (hm : stable E m) (i : I) (hh : ∀ j, ¬ E i j) : m i < 0 := by
  have hc : Upper E {i} := by
    intro k j h hk
    obtain rfl := mem_singleton.mp hk
    exact (hh _ h).elim
  obtain ⟨k,hk⟩ := exists_ne i
  have hn : ({i} : Finset I) ≠ univ := by
    intro h
    exact hk (mem_singleton.mp (show k ∈ ({i} : Finset I) by rw [h]; exact mem_univ k))
  simpa only [sum_singleton] using hm.2 _ hc (singleton_nonempty i) hn

theorem source (hm : stable E m) (i : I) (hh : ∀ j, ¬ E j i) : 0 < m i := by
  classical
  have hc : Upper E ({i} : Finset I)ᶜ := by
    intro k j h _
    exact mem_compl.mpr (fun he => hh k ((mem_singleton.mp he) ▸ h))
  obtain ⟨k,hk⟩ := exists_ne i
  have hn : ({i} : Finset I)ᶜ ≠ univ := by
    intro h
    have hi : i ∈ ({i} : Finset I)ᶜ := by rw [h]; exact mem_univ _
    simp at hi
  have he : (({i} : Finset I)ᶜ).Nonempty := ⟨k,by simp [hk]⟩
  have hx := hm.2 _ hc he hn
  have ht := sum_add_sum_compl {i} m
  rw [sum_singleton,hm.1] at ht
  linarith

theorem signs (hd : twoLayers E) (hw : ∀ i, 0 < w i)
    (hm : stable E (fun i => w i*s i)) : bipolar E s := by
  have hf (i j : I) (h : E i j) : 0 < s i ∧ s j < 0 := by
    constructor
    · exact pos_of_mul_pos_right (source hm i (fun k h' => hd k i j h' h)) (hw i).le
    · exact neg_of_mul_neg_right (negative hm j (fun k h' => hd i j k h h')) (hw j).le
  refine ⟨fun i => ?_,hf⟩
  by_cases he : ∃ j, E i j
  · obtain ⟨j,hj⟩ := he
    exact (hf i j hj).1.ne'
  · exact (neg_of_mul_neg_right (negative hm i (not_exists.mp he)) (hw i).le).ne

theorem forceMass (hm : stable E (fun i => w i*s i)) (hp : bipolar E s) (i : I) :
    0 < w i := by
  rcases lt_or_gt_of_ne (hp.1 i) with h|h
  · have hn : ∀ j, ¬ E i j := fun j h' => h.not_ge (hp.2 i j h').1.le
    have hx : w i*s i < 0 := negative hm i hn
    by_contra! hh
    exact hx.not_ge (mul_nonneg_of_nonpos_of_nonpos hh h.le)
  · have hn : ∀ j, ¬ E j i := fun j h' => h.not_ge (hp.2 j i h').2.le
    have hx : 0 < w i*s i := source hm i hn
    by_contra! hh
    exact hx.not_ge (mul_nonpos_of_nonpos_of_nonneg hh h.le)

end
end JointSlope
