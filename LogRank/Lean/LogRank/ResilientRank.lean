module

public import LogRank.ResilientPath

/-! Charge the rank of a perturbation on the selected rows and columns. The error may be dense. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {s u v g N : ℕ} {F : Fin m → Fin m → Bool}

variable [Fintype X] [Fintype Y] {l : X ↪ Fin m} {e : Y ↪ Fin m} {G : X → Y → Bool}

omit [Fintype X] [Fintype Y] in
theorem charge (h : Spread (commMatrix F) r g id) (l : X ↪ Fin m) (A : Finset X)
    (hu : 0 < u) (hur : u ≤ r) (hh : u ≤ A.card) :
    g*u < g*((commMatrix F).submatrix (fun i : A => l i.val) id).rank + u := by
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin u) ≤ Fintype.card ↥A by simpa)
  let a := (Function.Embedding.subtype (fun x => x ∈ A)).trans l
  have hp := h u hu hur (p.trans a)
  have hx := ((commMatrix F).submatrix (fun i : A => l i.val) id).rank_submatrix_le p id
  exact hp.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ hx) _)

def Error (F : Fin m → Fin m → Bool) (l : X ↪ Fin m) (e : Y ↪ Fin m)
    (G : X → Y → Bool) (d : ℕ) :=
  ((commMatrix F).submatrix l e - commMatrix G).rank ≤ d

omit [Fintype X] in
theorem Error.cuts (h : Error F l e G d) (A : Finset X) (B : Finset Y) :
    ((commMatrix F).submatrix (fun i : A => l i.val) (fun j : B => e j.val)).rank ≤
      d+(commMatrix (Subtable.cut G A B)).rank := by
  let E := ((commMatrix F).submatrix l e - commMatrix G).submatrix
    (Subtype.val : A → X) (Subtype.val : B → Y)
  have he : E.rank ≤ d := (Matrix.rank_submatrix_le _ _ _).trans h
  have hx : (commMatrix F).submatrix (fun i : A => l i.val) (fun j : B => e j.val) =
      E + commMatrix (Subtable.cut G A B) := by
    ext i j
    exact (sub_add_cancel _ _).symm
  rw [hx]
  exact (Contexts.add_rank _ _).trans (Nat.add_le_add_right he _)

omit [Fintype X] in
theorem test (h : Both F r g) (hr : (commMatrix F).rank = r)
    (hd : Error F l e G d) (A : Finset X) (B : Finset Y)
    (hu : 0 < u) (hur : u ≤ r) (hA : u ≤ A.card)
    (hv : 0 < v) (hvr : v ≤ r) (hB : v ≤ B.card)
    (hc : (commMatrix (Subtable.cut G A B)).rank ≤ t) :
    g*(u+v) < g*(r+d+t)+u+v := by
  have h₁ := charge h.1 l A hu hur hA
  have h₂ := charge h.2 e B hv hvr hB
  change g*v < g*((commMatrix F)ᵀ.submatrix (fun j : B => e j.val) id).rank + v at h₂
  rw [← transpose_submatrix,rank_transpose] at h₂
  have hx := rank_cross (commMatrix F) (fun i : A => l i.val) (fun j : B => e j.val)
  have hp := hd.cuts A B
  have ht := Nat.mul_le_mul_left g (hx.trans
    (Nat.add_le_add hr.le (hp.trans (Nat.add_le_add_left hc d))))
  rw [mul_add,mul_add _ r,mul_add] at ht
  rw [mul_add,mul_add _ (r+d),mul_add]
  omega

end LogRank.Resilient
