module

public import RankCompetition.NR01.GaleSweepGeometryRoute
public import RankCompetition.NR01.GaleTurns

/-! The same board and indexing work simultaneously for every
choice of pivot and for either direction of traversal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Sweep

open RankCompetition.NR01.Odd RankCompetition.NR01.Gale.Flag

namespace Geometry.Chart

variable {n L : ℕ} [NeZero L] {q : Pair n 9} {P : Picture q} {p : Fin 276}
  (D : Chart P p) (C : Cycle P.lhs P.rhs P.u P.v P.b P.c L)

lemma path_rotate (t i : ℕ) :
    D.path (C.rotate (slot L (t+L-1))) i = D.path C ((t+L-1+i)%L) := by
  have he : slot L (t+L-1) + slot L i = slot L ((t+L-1+i)%L) := by
    rw [slot_mod,slot_add]
  exact congrArg (fun a => (D.f (C.X a)).val) he

lemma path_reverse (t i : ℕ) :
    D.path (C.rotate (slot L (t+L-1))).reverse i = D.path C ((t+L+1-(i%L))%L) := by
  have hl := NeZero.pos L
  have hi : i%L ≤ t+L+1 := by have := Nat.mod_lt i hl; omega
  have h1 : slot L (t+L+1) = slot L (t+L-1)+1+1 := by
    rw [show t+L+1 = t+L-1+1+1 by omega,slot_succ,slot_succ]
  have he : slot L (t+L-1) + (1+1-slot L i) = slot L ((t+L+1-(i%L))%L) := by
    rw [slot_mod,slot_sub hi,slot_mod,h1]
    abel
  exact congrArg (fun a => (D.f (C.X a)).val) he

end Geometry.Chart

theorem routes {n : ℕ} [NeZero n] (hn : 25 ≤ n) (h : Factors (slack n) 9) :
    ∃ (p : Fin 276) (L : ℕ) (X : ℕ → ℕ), Route (board p) L X ∧
      ∀ t < L, ∃ Y Z : ℕ → ℕ, Route (board p) L Y ∧ Route (board p) L Z ∧
        (∀ i, Y i = X ((t+L-1+i)%L)) ∧ (∀ i, Z i = X ((t+L+1-(i%L))%L)) := by
  obtain ⟨q,⟨P⟩⟩ := Flag.model hn h
  obtain ⟨L,hL,_,⟨C⟩⟩ := Flag.cycle P.anchor P.gen P.rank P.other P.gen' P.rank' P.perp
    (hn.trans (Marks.count q P.cols))
  obtain ⟨p,⟨D⟩⟩ := Geometry.chart_exists P C hn
  refine ⟨p,L,D.path C,D.route C hn,fun t _ => ?_⟩
  let T := C.rotate (Geometry.slot L (t+L-1))
  exact ⟨D.path T,D.path T.reverse,D.route T hn,D.route T.reverse hn,
    D.path_rotate C t,D.path_reverse C t⟩

end RankCompetition.NR01.Gale.Sweep
