import AxisCode
import Mathlib.Data.Fintype.Option

noncomputable section
namespace Axis
variable {ι I J P : Type} [Fintype ι]

def relative (y : Option I → Bool) (i : I) := diff (y none) (y (some i))

def anchor (s : I → Bool) : Option I → Bool
  | none => false
  | some i => s i

theorem relative_anchor (s : I → Bool) : relative (anchor s) = s := rfl

def star (s : I → Bool) (i : I) : Edge (Option I) :=
  ⟨none,some i,by simp,s i⟩

theorem starCovers {T : P → Option I → Bool} (h : signsCover I T) :
    Function.Surjective (relative ∘ T) := by
  intro s
  obtain ⟨p,hp⟩ := h (star s) ⟨anchor s,fun _ => rfl⟩
  exact ⟨p,funext (fun i => hp i)⟩

theorem diffFlip (b x y : Bool) : diff (diff b x) (diff b y) = diff x y := by
  cases b <;> cases x <;> cases y <;> rfl

theorem rewritten (s : Option I → Bool) (i : Option I) :
    anchor (relative s) i = diff (s none) (s i) := by
  cases i
  · unfold anchor
    cases s none <;> rfl
  · rfl

theorem sameSigns (a b : Option I → Bool) (h : relative a = relative b)
    (e : Edge (Option I)) : bitHit a e ↔ bitHit b e := by
  have he (s : Option I → Bool) : bitHit (anchor (relative s)) e ↔ bitHit s e := by
    simp only [bitHit,rewritten,diffFlip]
  rw [← he a,h,he]

theorem allCover {T : P → Option I → Bool}
    (h : Function.Surjective (relative ∘ T)) : signsCover J T := by
  rintro E ⟨s,hs⟩
  obtain ⟨p,hp⟩ := h (relative s)
  exact ⟨p,fun j => (sameSigns _ _ hp _).mpr (hs j)⟩

theorem sharpCost [Fintype I] [Fintype P] {v : Ball ι} (hv : Active v) :
    (∃ T : P → Option I → Ball ι, detects I T) ↔
      2^Fintype.card I ≤ Fintype.card P := by
  classical
  rw [probes hv]
  constructor
  · rintro ⟨T,hT⟩
    simpa [Fintype.card_fun] using Fintype.card_le_of_surjective _ (starCovers hT)
  intro h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (I → Bool) ≤ Fintype.card P by simpa [Fintype.card_fun] using h)
  let T := anchor ∘ Function.invFun e
  refine ⟨T,allCover ?_⟩
  intro s
  refine ⟨e s,?_⟩
  simp [T,relative_anchor,Function.leftInverse_invFun e.injective s]

theorem uniformSize (J : Type) {v : Ball ι} (hv : Active v) :
    detects J (toVectors v (anchor (I := I))) :=
  toTest hv (allCover (fun s => ⟨s,rfl⟩))

end Axis
