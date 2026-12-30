module

public import LogRank.DyadEvent

/-! On the event that two independent variables coincide, the entropy
of their common value is bounded by the cost of that event. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

theorem matched_entropy (p q r : Law B) {w : ℝ} (hw : 0 < w)
    (he : ∀ x, w*r.val x = p.val x * q.val x) : H r ≤ -log w := by
  have hpq (x : B) (hx : 0 < r.val x) : 0 < p.val x ∧ 0 < q.val x := by
    have ha := mul_pos hw hx
    rw [he] at ha
    exact ⟨pos_of_mul_pos_left ha (nn q x),pos_of_mul_pos_right ha (nn p x)⟩
  have h₁ := cross_ge r p (fun x hx => (hpq x hx).1)
  have h₂ := cross_ge r q (fun x hx => (hpq x hx).2)
  have hs : cross r p + cross r q = -log w + H r := by
    rw [cross,cross,← E_add,H_eq,← E_const r (-log w),← E_add]
    apply E_eq
    intro x hx
    obtain ⟨hp,hq⟩ := hpq x hx
    rw [← neg_add,← neg_add,← Real.log_mul hp.ne' hq.ne',← Real.log_mul hw.ne' hx.ne',he]
  linarith only [h₁,h₂,hs]

theorem splice_independent (p : Law A) (X Y : A → B)
    (e : (A × A) ≃ (A × A))
    (he : ∀ z, p.val (e z).1 * p.val (e z).2 = p.val z.1 * p.val z.2)
    (hX : ∀ z, X (e z).1 = X z.1) (hY : ∀ z, Y (e z).1 = Y z.2) :
    law p (fun a => (X a,Y a)) = pair (law p X) (law p Y) := by
  rw [← law_pair p p X Y,← law_left p p (fun a => (X a,Y a))]
  apply law_ext
  intro g
  rw [E_law,E_law,E,E,← Equiv.sum_comp e]
  exact sum_congr rfl fun z _ => by simp only [pair,draw,he,hX,hY]

theorem coin_entropy (p : Law A) (X Y : A → B) {S : Finset A}
    (hs : ∀ a, a ∈ S ↔ X a = Y a) (hw : 0 < weight p S)
    (hi : law p (fun a => (X a,Y a)) = pair (law p X) (law p Y)) :
    info (within p S) X ≤ -log (weight p S) := by
  apply matched_entropy (law p X) (law p Y) (law (within p S) X) hw
  intro b
  have hh := congrArg (fun q : Law (B × B) => q.val (b,b)) hi
  change (law p (fun a => (X a,Y a))).val (b,b) = (law p X).val b * (law p Y).val b at hh
  rw [← hh]
  simp only [law,Finset.mul_sum,Prod.mk.injEq]
  apply sum_congr rfl
  intro a _
  by_cases hx : X a = b
  · simp only [ite_true,true_and,within_mul hw,hs,hx,eq_comm]
  simp [hx]

end LogRank.Dyad
