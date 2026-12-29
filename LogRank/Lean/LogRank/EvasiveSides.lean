module

public import LogRank.EvasiveFill

/-! The two sampled lists preserve full rank jointly. Long restrictions on either side preserve one-sided ranks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

def Wide (f : X → Y → Bool) (r g : ℕ) (a : Fin m → X) :=
  Spread (commMatrix f) r g a ∧ ((commMatrix f).submatrix a id).rank = r

omit [Fintype Y] in
theorem get_rows (M : Matrix X Y ℝ) (a : Fin m → X)
    (e : Fin m → Y) (U : Finset (Fin m)) (V : Finset (Fin m)) :
    (M.submatrix (fun i : U => a i.val) id).rank +
      (Mᵀ.submatrix (fun j : V => e j.val) id).rank ≤ M.rank +
        (M.submatrix (fun i : U => a i.val) (fun j : V => e j.val)).rank := by
  rw [← transpose_submatrix,rank_transpose]
  exact rank_cross M _ _

variable {a : Fin m → X} {e : Fin m → Y} {g : ℕ}

theorem full_rank (hr : (commMatrix f).rank = r)
    (ha : Wide f r g a) (he : Wide (Function.swap f) r g e) :
    (commMatrix (fun i j => f (a i) (e j))).rank = r := by
  have h := rank_cross (commMatrix f) a e
  have hh : ((commMatrix f).submatrix id e).rank = r := by
    rw [← rank_transpose,transpose_submatrix]
    exact he.2
  rw [ha.2,hh,hr] at h
  apply le_antisymm ((rank_pullInputs f a e).trans hr.le)
  change r ≤ ((commMatrix f).submatrix a e).rank
  omega

theorem cross (hr : (commMatrix f).rank = r) (ha : Wide f r g a)
    (he : Wide (Function.swap f) r g e) {A B : Finset (Fin m)}
    (hk : 0 < k) (hkr : k ≤ r) (hk' : k ≤ A.card) (hr' : r ≤ B.card) :
    g*k < g*(commMatrix (Subtable.cut (fun i j => f (a i) (e j)) A B)).rank+k+r := by
  have h₁ := ha.1.large hk hkr hk'
  have h₂ := he.1.large (hk.trans_le hkr) le_rfl hr'
  change g*r < g*((commMatrix f)ᵀ.submatrix (fun j : B => e j.val) id).rank+r at h₂
  have h₃ := Nat.mul_le_mul_left g (get_rows (commMatrix f) a e A B)
  rw [hr,mul_add,mul_add] at h₃
  change g*k < g*((commMatrix f).submatrix
    (fun i : A => a i.val) (fun j : B => e j.val)).rank+k+r
  omega

end LogRank.Evasive
