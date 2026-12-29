import AxisBall

noncomputable section
namespace Axis
variable {ι I : Type} [Fintype ι]

def diff (x y : Bool) : Bool := if x then !y else y

theorem test (a b : Bool) : diff a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

def pair (x : Ball ι) : Set (Ball ι) := {x,flip x}

def pick (P : Set (Ball ι)) (h : P.Nonempty) : Ball ι := h.choose

def pref (x : Ball ι) := pick (pair x) ⟨x,by simp [pair]⟩

open scoped Classical in
def sign (x : Ball ι) := decide (pref x ≠ x)

theorem signFlip {x : Ball ι} (hx : Active x) : sign (flip x) = !(sign x) := by
  classical
  have hp : pair (flip x) = pair x := by
    ext
    simp [pair,flip_flip,or_comm]
  have he : pref (flip x) = pref x := by
    unfold pref
    congr 1
  have h : pref x = x ∨ pref x = flip x := by
    change pref x ∈ pair x
    exact Classical.choose_spec (show (pair x).Nonempty from ⟨x,by simp [pair]⟩)
  unfold sign
  rw [he]
  rcases h with h|h <;> simp [h,moved hx,Ne.symm (moved hx)]

def along (v : Ball ι) (b : Bool) := if b then flip v else v

structure Edge (I : Type) where
  src : I
  dst : I
  distinct : src ≠ dst
  minus : Bool

def hits (u : I → Ball ι) (e : Edge I) :=
  Active (u e.src) ∧ u e.dst = along (u e.src) e.minus

def bitHit (s : I → Bool) (e : Edge I) := diff (s e.src) (s e.dst) = e.minus

theorem round {u : I → Ball ι} {e : Edge I} (h : hits u e) :
    bitHit (sign ∘ u) e := by
  obtain ⟨hx,hy⟩ := h
  unfold bitHit
  simp only [Function.comp_apply,hy,along]
  cases he : e.minus
  · simp only [Bool.false_eq_true, ite_false]
    cases sign (u e.src) <;> rfl
  · simp only [ite_true,signFlip hx]
    cases sign (u e.src) <;> rfl

theorem ray {v : Ball ι} (h : Active v) (s : I → Bool) (e : Edge I) :
    hits (along v ∘ s) e ↔ bitHit s e := by
  have g := flip_active h
  simp only [hits,Function.comp_apply,bitHit,along]
  cases s e.src <;> cases s e.dst <;> cases e.minus <;>
    simp [diff,flip_flip,g,h,moved h,Ne.symm (moved h)]

end Axis
