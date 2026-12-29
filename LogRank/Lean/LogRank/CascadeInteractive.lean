module

public import LogRank.CascadeSpread

/-! On every restriction it suffices to edit the answer table at one fixed error rate. The protocol for the edited table may be chosen freely. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Cascade

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure Abundant
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

def Approx (f : X → Y → Bool) (a k : ℕ) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (l : I ↪ X) (e : J ↪ Y), ∃ g : I → J → Bool, detCommComplexity g ≤ k ∧
      4*a*changes (fun i j => f (l i) (e j)) g ≤ Fintype.card I*Fintype.card J

variable [Fintype X] [Fintype Y]

theorem far (h : Limits f p (2*a)) {g : X → Y → Bool} (hd : detCommComplexity g+2 ≤ p) :
    Fintype.card X*Fintype.card Y < 4*a*changes f g := by
  have hh := h.protocols g 1 hd
  rw [pow_one,← Nat.mul_assoc 2 (2*a) _,← Nat.mul_assoc 2 2,show 2*2=4 by decide] at hh
  omega

theorem bound (h : Approx f a k) (hr : (commMatrix f).rank ≤ r)
    (ha : 0 < a) (hb : r ≤ a*4^j+1) : detCommComplexity f ≤ price r (k+2) j := by
  by_contra! hd
  obtain ⟨I,J,_,_,l,e,_,_,S,T,_,_,_,hS,hT,h₀⟩ := persistent hr ha hb hd
  let _ := hS.to_subtype
  let _ := hT.to_subtype
  have h₁ := (h₀ S Subset.rfl T Subset.rfl 0 (by omega) (by simp) (by simp)).1
  let u : ↥S ↪ X := (Function.Embedding.subtype (fun i => i ∈ S)).trans l
  let v : ↥T ↪ Y := (Function.Embedding.subtype (fun i => i ∈ T)).trans e
  obtain ⟨g,hg,he⟩ := h u v
  exact (far (g := g) h₁ (by omega)).not_ge he

end LogRank.Cascade
