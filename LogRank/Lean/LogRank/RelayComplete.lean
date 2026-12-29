module

public import LogRank.RelaySamples

/-! From an exact protocol on each large pair of samples to one protocol on the whole table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {R : Finset X} {S : Finset Y}

theorem hit_inv {U : Finset I} [Nonempty ↥U] {l : I → X} {x : X} (h : x ∈ U.image l) :
    l (Function.invFun (fun i : U => l i) x).val = x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact Function.invFun_eq (f := fun x : U => l x) (b := l i) ⟨⟨i,hi⟩,rfl⟩

theorem on_image {U : Finset I} {V : Finset J} (hu : U.Nonempty) (hv : V.Nonempty)
    (l : I → X) (r : J → Y)
    (hp : Computes (fun (i : U) (j : V) => f (l i) (r j)) c) :
    Patch f (U.image l) (V.image r) c := by
  let : Nonempty ↥U := hu.to_subtype
  let : Nonempty ↥V := hv.to_subtype
  obtain ⟨P,hP,hd⟩ := hp.pullInputs (Function.invFun (fun i : U => l i))
    (Function.invFun (fun j : V => r j))
  refine ⟨P,hd,fun x hx y hy => ?_⟩
  rw [hP]
  exact congrArg₂ f (hit_inv hx) (hit_inv hy)

theorem positive [Fintype I] [Nonempty I] {A : Finset I}
    (h : 15*Fintype.card I ≤ 16*A.card) : A.Nonempty :=
  card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos (by decide) Fintype.card_pos).trans_le h))

variable [Fintype X] [Fintype Y]

theorem Typical.wide (h : Typical f c) : Wide f 16 c := by
  intro w v hw hv
  have : Nonempty (samples w) := Fintype.card_pos_iff.mp ((card_samples w).symm ▸ hw)
  have : Nonempty (samples v) := Fintype.card_pos_iff.mp ((card_samples v).symm ▸ hv)
  obtain ⟨U,V,hu,hv,hp⟩ := h (samples w) (samples v) original original
  exact ⟨_,_,fit_image hu,fit_image hv,on_image (positive hu) (positive hv) _ _ hp⟩

theorem Typical.protocol [Nonempty X] [Nonempty Y] (h : Typical f c) :
    Computes f (4*height (bitMatrix f).rank+c) :=
  h.wide.protocol

end LogRank.Relay
