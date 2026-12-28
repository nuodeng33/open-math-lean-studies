module

public import StructureCompetition.ProjectionBands.VerticalPair

/-! Strict order for interpolation, also across runs of coincident walls. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Triangulation
open scoped Classical
noncomputable section

namespace Vertical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {K : Set E} {u v : Fin (n+1) → E → ℝ}

variable {a b : Fin (n+1) → ℝ} {i j k r : Fin (n+1)} {t s : ℝ}

lemma end_left {A B C D : ℝ} (h : A = B ↔ C = D) (e : mix C D t = C) :
    mix A B t = A := by
  unfold mix at *
  have hz : (D-C)*t = 0 := by linarith
  rcases mul_eq_zero.mp hz with he|he
  · rw [h.mpr (sub_eq_zero.mp he).symm,sub_self,zero_mul,add_zero]
  rw [he,mul_zero,add_zero]

lemma end_right {A B C D : ℝ} (h : A = B ↔ C = D) (e : mix C D t = D) :
    mix A B t = B := by
  unfold mix at *
  have hz : (D-C)*(t-1) = 0 := by rw [mul_sub,mul_one];linarith
  rcases mul_eq_zero.mp hz with he|he
  · rw [h.mpr (sub_eq_zero.mp he).symm,sub_self,zero_mul,add_zero]
  rw [sub_eq_zero.mp he,mul_one,add_sub_cancel]

lemma strict_step (ha : Monotone a) (hb : Monotone b)
    (he : ∀ i j, a i = a j ↔ b i = b j) (ij : i ≤ j)
    (h : mix (a i) (a j) t < mix (a i) (a j) s) :
    mix (b i) (b j) t < mix (b i) (b j) s := by
  have hn : a i ≠ a j := fun e => by simp [mix,e] at h
  have hp := sub_pos.mpr ((hb ij).lt_of_ne (mt (he _ _).mpr hn))
  have ts : t < s := by
    by_contra! H
    exact h.not_ge (add_le_add le_rfl (mul_le_mul_of_nonneg_left H (sub_nonneg.mpr (ha ij))))
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left ts hp)

lemma Match.strict {x y z w : ℝ} (h : Match a b x y) (g : Match a b z w)
    (ha : Monotone a) (hb : Monotone b)
    (he : ∀ i j, a i = a j ↔ b i = b j) (lt : x < z) : y < w := by
  obtain ⟨i,j,ij,t,ht,rfl,rfl⟩ := h
  obtain ⟨k,r,kr,s,hs,rfl,rfl⟩ := g
  have u := between (ha ij.1) ht
  have v := between (ha kr.1) hs
  have p := between (hb ij.1) ht
  have q := between (hb kr.1) hs
  have ir : i < r := lt_of_not_ge fun h => lt.not_ge (v.2.trans ((ha h).trans u.1))
  by_cases jk : j ≤ k
  · refine (p.2.trans ((hb jk).trans q.1)).lt_of_ne ?_
    intro eq
    have e₁ := le_antisymm p.2 (eq.symm ▸ ((hb jk).trans q.1))
    have e₂ := le_antisymm (hb jk) (q.1.trans_eq (eq.symm.trans e₁))
    have e₃ := eq.symm.trans (e₁.trans e₂)
    exact lt.ne ((end_right (he i j) e₁).trans
      (((he _ _).mpr e₂).trans (end_left (he k r) e₃).symm))
  have ki := (ij.2 k).resolve_right jk
  have jr := (ij.2 r).resolve_left ir.not_ge
  have ri := (kr.2 i).resolve_right ir.not_ge
  have rj := (kr.2 j).resolve_left jk
  obtain rfl := le_antisymm ki ri
  obtain rfl := le_antisymm rj jr
  exact strict_step ha hb he ij.1 lt

lemma Match.unique {x y z : ℝ} (h : Match a b x y) (g : Match a b x z)
    (ha : Monotone a) (hb : Monotone b)
    (he : ∀ i j, a i = a j ↔ b i = b j) : y = z := by
  have rev : ∀ i j, b i = b j ↔ a i = a j := fun i j => (he i j).symm
  exact le_antisymm (le_of_not_gt fun lt => lt_irrefl _ (g.flip.strict h.flip hb ha rev lt))
    (le_of_not_gt fun lt => lt_irrefl _ (h.flip.strict g.flip hb ha rev lt))

end Vertical

end
end StructureCompetition.ProjectionBands
