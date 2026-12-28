module

public import StableProfiles.Row

@[expose] public section
namespace MultiplicationBudget.StableProfiles
open ReverseBounds LocalFlags Finset MeasureTheory
noncomputable section

namespace Row

def top (p : Row) := band (p.y-p.x) p.y

variable (p q : Row)

lemma top_int : Integrable p.top := band_integrable ..

lemma top_area : (∫ t, p.top t) = p.x := by
  rw [top,band_area (sub_le_self _ p.range.1),sub_sub_cancel]

lemma values (t : ℝ) :
    (p.ρ t = 0 ∧ p.top t = 0) ∨
    (p.ρ t = 1/2 ∧ p.top t = 0) ∨
    (p.ρ t = 1 ∧ p.top t = 1) := by
  rw [middle,top]
  rcases le_or_gt t p.y with ht|ht
  · rcases lt_or_ge (p.y-p.x) t with ht'|ht'
    · exact Or.inr (Or.inr ⟨strip_one p.range.2 ht' ht,band_one ht' ht⟩)
    rw [band_zero (Or.inl ht')]
    rcases le_or_gt t (p.y+p.x-2) with l|l
    · exact Or.inl ⟨strip_early p.range.2 l,rfl⟩
    right;left
    rw [strip,band_one l ht,band_zero (Or.inl ht')]
    simp
  exact Or.inl ⟨strip_late _ ht,band_zero (Or.inr ht)⟩

lemma sq_eq (t : ℝ) : p.ρ t * p.ρ t = (p.ρ t+p.top t)/2 := by
  rcases p.values t with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h'] <;> norm_num

lemma half_gap (t : ℝ) : 2*|p.ρ t-1/2| = 1-2*p.ρ t+2*p.top t := by
  rcases p.values t with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h'] <;> norm_num

lemma energy : p.E p = (1+p.x)/2 := by
  unfold E overlap
  simp_rw [sq_eq]
  rw [integral_div,integral_add p.int p.top_int,p.unit,p.top_area]

lemma generous : 2*p.E q ≤ p.E p + q.E q := by
  rw [E,E,E,overlap,overlap,overlap,←integral_const_mul,
    ←integral_add (p.density.product _ p.int) (q.density.product _ q.int)]
  apply integral_mono ((p.density.product _ q.int).const_mul _)
    ((p.density.product _ p.int).add (q.density.product _ q.int))
  intro t
  change 2*(p.ρ t*q.ρ t) ≤ p.ρ t*p.ρ t + q.ρ t*q.ρ t
  linarith only [sq_nonneg (p.ρ t-q.ρ t)]

lemma strong : 2*p.E q ≤ (2+p.x+q.x)/2 := by
  have h := p.generous q
  rw [p.energy,q.energy] at h
  linarith only [h]

end Row

end
end MultiplicationBudget.StableProfiles
