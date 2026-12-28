module

public import LogRank.SparseMaskSquare

/-! Every table violating the indicated depth bound contains
a single square of input positions with an obstruction in both
directions. The placements of local witnesses need not align. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {m R h : ℕ} {f : X → Y → Bool}

def Sparse (f : X → Y → Bool) (m : ℕ) :=
  ∃ (a n d k g : ℕ) (z : X → Fin a → ℝ) (t c : ℝ) (Q : X → Y → Prop),
    0 ≤ t ∧ 0 < d ∧ (∀ x, 8*(n*t)*(z x ⬝ᵥ z x) ≤ d) ∧ 32 ≤ (1+4*c)^n ∧
    (∀ i x, Q x i → localMask z t x (fun y => signedBit (f y i)) c) ∧ 0 < k ∧
    Fintype.card X * Fintype.card Y ≤ k * population Q ∧ 4*k*m ≤ g ∧
    g ≤ Fintype.card Y ∧ budget a d g * g < Fintype.card X

theorem Sparse.square (hs : Sparse f m) (hm : 0 < m) : Grid.HasSquare f m := by
  obtain ⟨a,n,d,k,g,z,t,c,Q,ht,hd,hr,hn,hc,hk,he,h₀,hg,hx⟩ := hs
  exact sparse_any ht hd hr hn hc hk hm he h₀ hg (by simpa using hx)

def Rule (f : X → Y → Bool) (R h : ℕ) : Prop :=
  ∀ (l : Fin (2^h) → X) (r : Fin (2^h) → Y),
    let g := fun i j => f (l i) (r j)
    Sparse g (Grid.side (2*R) h) ∨ Sparse (Function.swap g) (Grid.side (2*R) h)

omit [Fintype X] [Fintype Y] in
theorem Rule.ramsey (e : Rule f R h) (hR : 0 < R) (hh : 0 < h) :
    Grid.Ramsey f R h := by
  intro l r
  have hm : 0 < Grid.side (2*R) h := by unfold Grid.side; positivity
  rcases e l r with he|he
  · exact he.square hm
  obtain ⟨b,u,v,hb⟩ := he.square hm
  exact ⟨b,v,u,fun i j => hb j i⟩

theorem sparse_protocol (e : Rule f R h) (hR : 0 < R) (hh : 0 < h)
    (hf : (bitMatrix f).rank ≤ R) :
    Computes f (height R * (((2+height R)*(16*h)+4)+height R)+4) :=
  (e.ramsey hR hh).protocol hh hf

theorem sparse_obstruction (hR : 0 < R) (hh : 0 < h) (hf : (bitMatrix f).rank ≤ R)
    (he : ¬ Computes f (height R * (((2+height R)*(16*h)+4)+height R)+4)) :
    ∃ (l : Fin (2^h) → X) (r : Fin (2^h) → Y),
      let g := fun i j => f (l i) (r j)
      ¬Sparse g (Grid.side (2*R) h) ∧ ¬Sparse (Function.swap g) (Grid.side (2*R) h) := by
  have hu : ¬ Rule f R h := fun e => he (sparse_protocol e hR hh hf)
  obtain ⟨l,hl⟩ := not_forall.mp hu
  obtain ⟨r,hr⟩ := not_forall.mp hl
  exact ⟨l,r,not_or.mp hr⟩

end LogRank.Angle
