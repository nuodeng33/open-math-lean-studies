module

public import LogRank.CascadeRound

/-! An exact protocol from hereditary low-depth predictions with arbitrary average error. The square-root loss is outside the logarithm of rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Cascade

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure Abundant
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

def Cheap (f : X → Y → Bool) (r b k : ℕ) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (l : I ↪ X) (e : J ↪ Y), ∃ g : I → J → Bool, detCommComplexity g ≤ k ∧
      r*changes (fun i j => f (l i) (e j)) g ≤ b*(Fintype.card I*Fintype.card J)

theorem tune (h : Cheap f r b k) (hr : 8*b < r) (hj : 8*b ≤ 4^j) :
    ∃ a : ℕ, 0 < a ∧ r ≤ a*4^j+1 ∧ Approx f a k := by
  by_cases hb : b = 0
  · subst b
    refine ⟨r,by omega,by have := Nat.le_mul_of_pos_right r (show 0 < 4^j by positivity);omega,?_⟩
    intro I J _ _ _ _ l e
    obtain ⟨g,hg,he⟩ := h l e
    refine ⟨g,hg,?_⟩
    rw [zero_mul] at he
    rw [mul_assoc]
    omega
  let a := r/(4*b)
  have hp : 0 < a := Nat.div_pos (by omega) (by omega)
  have hl := Nat.div_mul_le_self r (4*b)
  have hh : r ≤ a*(8*b) := by
    have he := Nat.mod_add_div r (4*b)
    have hu := Nat.mod_lt r (show 0 < 4*b by omega)
    have hx := Nat.le_mul_of_pos_right (4*b) hp
    rw [show a*(8*b)=2*(4*b*a) by ring]
    change r%(4*b)+4*b*a=r at he
    omega
  refine ⟨a,hp,(hh.trans (Nat.mul_le_mul_left a hj)).trans (Nat.le_succ _),?_⟩
  intro I J _ _ _ _ l e
  obtain ⟨g,hg,he⟩ := h l e
  refine ⟨g,hg,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
  rw [← Nat.mul_assoc,show b*(4*a)=a*(4*b) by ring]
  exact (Nat.mul_le_mul_right _ hl).trans he

def payment (r k b : ℕ) :=
  (height r+1)*(k+6+height r)+200000*Nat.sqrt (32*b)+3

variable [Fintype X] [Fintype Y]

theorem exact_of_edits (hr : (commMatrix f).rank ≤ r) (h : Cheap f r b k) :
    detCommComplexity f ≤ payment r k b := by
  obtain ⟨j,hj,hc⟩ := round b
  have hp : price r (k+2) j ≤ payment r k b := by
    unfold price payment
    rw [show k+2+4=k+6 by omega]
    gcongr
  by_cases he : 8*b < r
  · obtain ⟨a,ha,hb,hh⟩ := tune h he hj
    exact (bound hh hr ha hb).trans hp
  exact (fallback hr (j := j) (by omega) _).trans hp

end LogRank.Cascade
