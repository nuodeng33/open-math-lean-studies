module

public import LogRank.SpreadTriangle

/-! Costs of convolution and of disintegrating a law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


theorem mix_left (p : Law A) (q : Law B) (F : A → Law C) :
    mix (pair p q) (fun z => F z.1) = mix p F := by
  apply law_ext
  intro w
  simp only [E_mix,E_pair,E_const]

theorem mix_right (p : Law A) (q : Law B) (F : B → Law C) :
    mix (pair p q) (fun z => F z.2) = mix q F := by
  apply law_ext
  intro w
  simp only [E_mix,E_pair,E_const]

theorem E_law_const (p : Law A) (q : A → Law C) (F : A → B) (J : C → ℝ) :
    E (law p F) (fun b => E (mix (fiber p F b) q) J) = E (mix p q) J := by
  rw [← E_mix,integrated]

variable [AddCommGroup G]

theorem self_le (ht : Binary G) (p q : Law G) : R p p ≤ 2 * R p q := by
  have h := triangle ht p q p
  rw [R_comm q p,← two_mul] at h
  exact h

theorem plus_price (ht : Binary G) (p q : Law G) :
    R (plus p q) p ≤ 3 * R p q := by
  have h := sum_drop q p p
  rw [plus_comm q p] at h
  have hs := self_le ht p q
  unfold R at hs ⊢
  linarith only [hs,h,H_plus_left p q,H_plus_right p q]

theorem mix_price (p : Law A) (f : A → Law G) (q : Law G) :
    E p (fun a => R (f a) q) ≤ R (mix p f) q + H (mix p f) - E p (fun a => H (f a)) := by
  have h := mix_ge p (fun a => plus (f a) q)
  rw [← plus_mix] at h
  simp only [R,E_sub,E_mul,E_const]
  linarith only [h]

/-- The variational inequality at a minimizer, using twice the usual
entropic Ruzsa distance. Entropies are in nats. -/
def Stable (p q : Law G) :=
  ∀ u v : Law G, 512 * (R p q - R u v) ≤ R u p + R v q

theorem Stable.avg {p q : Law G} (h : Stable p q) (m : Law A) (f g : A → Law G) :
    512 * (R p q - E m (fun a => R (f a) (g a))) ≤
      R (mix m f) p + H (mix m f) - E m (fun a => H (f a)) +
        (R (mix m g) q + H (mix m g) - E m (fun a => H (g a))) := by
  have hle := E_le (p := m) (f := fun a => 512 * (R p q - R (f a) (g a)))
    (g := fun a => R (f a) p + R (g a) q) (fun a _ => h (f a) (g a))
  rw [E_mul,E_sub,E_const,E_add] at hle
  exact hle.trans (add_le_add (mix_price _ _ _) (mix_price _ _ _))

end LogRank.Spread
