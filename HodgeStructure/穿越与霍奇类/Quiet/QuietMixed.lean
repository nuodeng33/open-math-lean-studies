import QuietFiber

namespace QuietSlope
open Finset JointSlope
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}


theorem shifted (w t u v : I → ℝ) (b : ℝ)
    (h : (∑ i, w i*(t i * t i))=b)
    (hd : (∑ i, w i*(t i * v i))=0)
    (he : (∑ i, w i*(t i * (u i-(v i+t i/2))))=0) :
    (∑ i, w i*(t i * u i))=b/2 := by
  have hL : (∑ i, w i*(t i * (u i-(v i+t i/2)))) =
      (∑ i, w i*(t i*u i))-(∑ i, w i*(t i*v i))-(∑ i, w i*(t i*t i))/2 := by
    rw [←sum_sub_distrib,sum_div,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  linarith

theorem excluded (hd : twoLayers E) (hw : ∀ i, 0 < w i)
    (hs : ∀ i j, E i j → t i=t j ∨ s i=s j) (h : (∑ i, w i*(s i * t i)) ≠ 0)
    (u : I → ℝ) :
    ∃ c : ℝ, 0<c ∧ ¬semistable E (fun i => w i*(s i+c*u i)) := by
  by_contra! hm
  exact h (allRatios hd hw hm hs)

theorem highOrder (hd : twoLayers E) (hw : ∀ i, 0 < w i)
    (hs : ∀ i j, E i j → u i=u j ∨ t i=t j)
    {b : ℝ} (hb : 0 < b)
    (h : (∑ i, w i*(t i * t i))=b)
    {v : I → ℝ}
    (hd' : (∑ i, w i*(t i * v i))=0)
    (he : (∑ i, w i*(t i * (u i-(v i+t i/2))))=0)
    (x : I → ℝ) :
    ∃ c : ℝ, 0<c ∧ ¬semistable E (fun i => w i*(t i+c*x i)) :=
  excluded hd hw hs (by rw [shifted w t u v b h hd' he]; exact (half_pos hb).ne') x

omit [Fintype I] in
theorem simultaneous {P : Type*} [Fintype P] (a b : P → ℝ)
    (h : ∀ p, b p ≤ a p) (he : ∑ p, a p = ∑ p, b p) :
    ∀ p, a p = b p := by
  intro p
  by_contra hn
  have hl : (∑ p, b p) < ∑ p, a p :=
    sum_lt_sum (fun q _ => h q) ⟨p,mem_univ _,lt_of_le_of_ne (h p) (Ne.symm hn)⟩
  exact hl.ne he.symm

end
end QuietSlope
