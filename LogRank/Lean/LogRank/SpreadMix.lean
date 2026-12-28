module

public import LogRank.SpreadCoupling

/-! Entropy of a finite mixture and the equality case of concavity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


def cross (p q : Law A) := E p fun a => -log (q.val a)

theorem loss (p q : Law A) (h : ∀ a, 0 < p.val a → 0 < q.val a) :
    (∑ a, (√(p.val a) - √(q.val a))^2) ≤ cross p q - H p := by
  have he (a : A) : (√(p.val a) - √(q.val a))^2 ≤
      p.val a * log (p.val a) - p.val a * log (q.val a) - p.val a + q.val a := by
    rcases (nn p a).eq_or_lt with ha|ha
    · simp [← ha,sq_sqrt (nn q a)]
    exact Moment.sqrt_bill ha.le (h a ha)
  have hs := sum_le_sum (s := univ) fun a _ => he a
  simp only [sum_add_distrib,sum_sub_distrib,total] at hs
  simp only [cross,E,H,Moment.entropy,mul_neg,sum_neg_distrib]
  linarith only [hs]

theorem cross_ge (p q : Law A) (h : ∀ a, 0 < p.val a → 0 < q.val a) :
    H p ≤ cross p q :=
  sub_nonneg.mp ((sum_nonneg fun _ _ => sq_nonneg _).trans (loss p q h))

theorem cross_eq (p q : Law A) (h : ∀ a, 0 < p.val a → 0 < q.val a)
    (he : H p = cross p q) : p = q := by
  apply Subtype.ext
  funext a
  have hs := (single_le_sum (f := fun z => (√(p.val z) - √(q.val z))^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)).trans (loss p q h)
  rw [← he,sub_self] at hs
  have hu := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))
  exact (Real.sqrt_inj (nn p a) (nn q a)).mp hu

theorem mix_cross (p : Law A) (q : A → Law B) :
    E p (fun a => cross (q a) (mix p q)) = H (mix p q) := by
  rw [H_eq,E_mix]
  rfl

theorem mix_ge (p : Law A) (q : A → Law B) :
    E p (fun a => H (q a)) ≤ H (mix p q) := by
  rw [← mix_cross]
  exact E_le fun _ ha => cross_ge _ _ fun _ hb => mix_pos p q ha hb

theorem mix_eq {p : Law A} {q : A → Law B} (h : E p (fun a => H (q a)) = H (mix p q))
    {a : A} (ha : 0 < p.val a) : q a = mix p q := by
  rw [← mix_cross] at h
  have hl (i : A) (hi : 0 < p.val i) : H (q i) ≤ cross (q i) (mix p q) :=
    cross_ge _ _ fun _ hb => mix_pos p q hi hb
  exact cross_eq _ _ (fun _ hb => mix_pos p q ha hb) (E_tight hl h a ha)

end LogRank.Spread
