module

public import LogRank.CascadeWitness

/-! The same absolute minority fraction applies at every possible scale of failure. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Cascade

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure Abundant
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] {S : Finset X} {T : Finset Y}

theorem uniform (hc : Core f s (spend p m) S T) (ha : 0 < a)
    (hs : s ≤ a*4^m+1) : Spread f S T p (2*a) := by
  cases m with
  | zero =>
    have h := direct hc (q := p) (by unfold spend;omega)
    intro U hu V hv hx hy w
    rw [pow_zero,mul_one] at hs
    exact (h U hu V hv hx hy w).trans (Nat.mul_le_mul_right _ (by omega))
  | succ m =>
    have hm : 0 < a*4^(m+1) := by positivity
    have hj : s+1 ≤ a*4^(m+2) := by
      rw [pow_succ 4 (m+1),← mul_assoc]
      omega
    exact boosted hc ha hj (by rw [spend,extra];omega)

theorem persistent (hr : (commMatrix f).rank ≤ r) (ha : 0 < a) (hb : r ≤ a*4^j+1)
    (hd : price r p j < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y)
      (s m : ℕ) (S : Finset I) (T : Finset J),
      let g := fun i j => f (l i) (e j)
      s ≤ r ∧ s ≤ a*4^m+1 ∧ Core g s (spend p m) S T ∧ S.Nonempty ∧ T.Nonempty ∧
      ∀ U ⊆ S, ∀ V ⊆ T, ∀ q ≤ p, S.card ≤ 2^q*U.card → T.card ≤ 2^q*V.card →
        Limits (block g U V) (p-q) (2*a) ∧
        Limits (block (Function.swap g) V U) (p-q) (2*a) := by
  obtain ⟨I,J,_,_,l,e,s,m,S,T,hs,hm,hc⟩ := witness hr hb hd
  refine ⟨I,J,‹_›,‹_›,l,e,s,m,S,T,hs,hm,hc,hc.left.nonempty,hc.right.nonempty,?_⟩
  intro U hu V hv q hq hx hy
  have hl : q+0 ≤ spend p m := by unfold spend;omega
  have hU := (hc.left.inherit hu hx hl).nonempty
  have hV := (hc.right.inherit hv hy hl).nonempty
  have h₁ := uniform hc ha hm
  have h₂ := uniform hc.swap ha hm
  rw [← Nat.add_sub_of_le hq] at h₁ h₂
  exact ⟨h₁.limits (by omega) hu hv hx hy hU hV,h₂.limits (by omega) hv hu hy hx hV hU⟩

end LogRank.Cascade
