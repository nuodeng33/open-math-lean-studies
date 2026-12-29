module

public import LogRank.EvasiveWitness
public import LogRank.OneColorPanels
public import LogRank.SliceGap

/-! Every small list keeps its one-sided rank inside the chosen square, in both orientations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

def Both (F : Fin m → Fin m → Bool) (r g : ℕ) :=
  Spread (commMatrix F) r g id ∧ Spread (commMatrix (Function.swap F)) r g id

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

variable {a : Fin m → X} {e : Fin m → Y} {g : ℕ}

omit [Fintype Y] in
theorem inherit_rows (hr : (commMatrix f).rank = r) (ha : Wide f r g a)
    (he : Wide (Function.swap f) r g e) :
    Spread (commMatrix (fun i j => f (a i) (e j))) r g id := by
  intro k hk hkr l
  have h := rank_cross (commMatrix f) (a ∘ l) e
  have hh : ((commMatrix f).submatrix id e).rank = r := by
    rw [← rank_transpose,transpose_submatrix]
    exact he.2
  rw [hh,hr] at h
  have hx : ((commMatrix f).submatrix (a ∘ l) id).rank ≤
      ((commMatrix f).submatrix (a ∘ l) e).rank := by omega
  exact (ha.1 k hk hkr l).trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left g hx) _)

theorem both (hr : (commMatrix f).rank = r) (ha : Wide f r g a)
    (he : Wide (Function.swap f) r g e) :
    Both (fun i j => f (a i) (e j)) r g :=
  ⟨inherit_rows hr ha he,
    inherit_rows (f := Function.swap f) ((swap_rank f).trans hr) he ha⟩

theorem packed (hr : (commMatrix f).rank = r) (hr' : 2 ≤ r) (hm : r ≤ 2^n)
    (hg : 2 ≤ g) (h : ¬ Direction f (Sparse.retain g r) (2^fee g n)) :
    ∃ (u : Fin (2^n) ↪ X) (v : Fin (2^n) ↪ Y),
      let F := fun i j => f (u i) (v j)
      (commMatrix F).rank = r ∧ Both F r g := by
  obtain ⟨h₁,h₂⟩ := not_or.mp h
  obtain ⟨l,hl⟩ := list_of_failure hr hm (by omega : 0 < g) h₁
  obtain ⟨s,hs⟩ := list_of_failure (f := Function.swap f) ((swap_rank f).trans hr) hm
    (by omega : 0 < g) h₂
  exact ⟨⟨l,hl.1.injective hr' hg⟩,⟨s,hs.1.injective hr' hg⟩,
    full_rank (a := l) (e := s) (g := g) hr hl hs,both (a := l) (e := s) (g := g) hr hl hs⟩

end LogRank.Evasive
