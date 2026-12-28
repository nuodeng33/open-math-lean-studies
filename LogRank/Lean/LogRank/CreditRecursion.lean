module

public import LogRank.CreditSquare

/-! It suffices to control a sublist of the readouts on each sampled
table. Either orientation can be used, independently across lists. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {f : X → Y → Bool} {m R h : ℕ}

def Subtest (f : X → Y → Bool) (m : ℕ) : Prop :=
  ∃ (r g a n d k : ℕ) (l : Fin r ↪ X) (w : Fin g ↪ Y) (z : Fin r → Fin a → ℝ)
    (t : ℝ) (c : Fin g → Fin r → ℝ),
    let s := cuts (fun i j => f (l i) (w j))
    0 < r ∧ 2*k ≤ m ∧ 4*m ≤ g ∧ 0 ≤ t ∧ affordable z (n*t) d ∧
    (∀ j i, Separates (kernel t z) i (s j) (c j i)) ∧ within s c n k ∧
    8 * (a+1)^d * (16^k*m) ≤ r

omit [Fintype X] [Fintype Y] in
theorem Subtest.square (e : Subtest f m) (hm : 0 < m) : Grid.HasSquare f m := by
  obtain ⟨r,g,a,n,d,k,l,w,z,t,c,hr,hk,hg,ht,hd,hc,he,hx⟩ := e
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨b,u,v,hb⟩ := local_square (f := fun i j => f (l i) (w j))
    hm hk (by simpa using hg) ht hd hc he (by simpa using hx)
  exact ⟨b,u.trans l,v.trans w,hb⟩

def Faces (f : X → Y → Bool) (R h : ℕ) : Prop :=
  ∀ (l : Fin (2^h) → X) (r : Fin (2^h) → Y),
    let g := fun i j => f (l i) (r j)
    Subtest g (Grid.side (2*R) h) ∨ Subtest (Function.swap g) (Grid.side (2*R) h)

omit [Fintype X] [Fintype Y] in
theorem Faces.ramsey (e : Faces f R h) (hR : 0 < R) (hh : 0 < h) :
    Grid.Ramsey f R h := by
  intro l r
  have hm : 0 < Grid.side (2*R) h := by unfold Grid.side; positivity
  rcases e l r with he|he
  · exact he.square hm
  obtain ⟨b,u,v,hb⟩ := he.square hm
  exact ⟨b,v,u,fun i j => hb j i⟩

theorem protocol (e : Faces f R h) (hR : 0 < R) (hh : 0 < h)
    (hf : (bitMatrix f).rank ≤ R) :
    Computes f (height R * (((2+height R)*(16*h)+4)+height R)+4) :=
  (e.ramsey hR hh).protocol hh hf

theorem obstruction (hR : 0 < R) (hh : 0 < h) (hf : (bitMatrix f).rank ≤ R)
    (he : ¬ Computes f (height R * (((2+height R)*(16*h)+4)+height R)+4)) :
    ∃ (l : Fin (2^h) → X) (r : Fin (2^h) → Y),
      let g := fun i j => f (l i) (r j)
      ¬Subtest g (Grid.side (2*R) h) ∧ ¬Subtest (Function.swap g) (Grid.side (2*R) h) := by
  have hu : ¬ Faces f R h := fun e => he (protocol e hR hh hf)
  obtain ⟨l,hl⟩ := not_forall.mp hu
  obtain ⟨r,hr⟩ := not_forall.mp hl
  exact ⟨l,r,not_or.mp hr⟩

end LogRank.Angle
