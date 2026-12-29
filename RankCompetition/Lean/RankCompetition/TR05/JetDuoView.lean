module

public import RankCompetition.TR05.JetDuoData
public import RankCompetition.TR05.JetCircuitAppend

/-!
Each source now supplies two independent jets, whose lengths may vary freely from row to row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Duo
open RankCompetition.TR05.Group Polynomial Circuit
variable {I A B : Type} {s d r a b : ℕ}

abbrev Key (I : Type) := I × Bool
abbrev P (i : I) : Key I := (i,false)
abbrev Q (i : I) : Key I := (i,true)

namespace Data
variable (D : Data I)
def len (k : Key I) := if k.2 then D.l k.1 else D.p k.1
def dest (k : Key I) := if k.2 then D.second k.1 else D.f k.1

structure View (z : Key I → Seed A B) (j : I) (W : Space A B) : Prop where
  base : ∀ i k, k < D.len i → line (z i) k ∈ W
  selfX : ∀ i : Key I, i.1 = j → ∀ k < D.len i, ∀ v, outer (dx (z i) k) v ∈ W
  selfY : ∀ i : Key I, i.1 = j → ∀ k < D.len i, ∀ u, outer u (dy (z i) k) ∈ W
  move : ∀ i, D.dest i = j → ∀ k l, k+1 < D.len i → l+1 < D.len i → shift (z i) k l ∈ W
  pq : ∀ i, D.f i = j → ∀ k < D.p i, ∀ l < D.l i, outer (dx (z (P i)) k) (dy (z (Q i)) l) ∈ W
  qp : ∀ i, D.f i = j → ∀ k < D.l i, ∀ l < D.p i, outer (dx (z (Q i)) k) (dy (z (P i)) l) ∈ W

def least (z : Key I → Seed A B) (j : I) : Space A B where
  carrier := {g | ∀ W, D.View z j W → g ∈ W}
  zero_mem' := fun W _ => W.zero_mem
  add_mem' := fun h g W hw => W.add_mem (h W hw) (g W hw)
  smul_mem' := fun c _ h W hw => W.smul_mem c (h W hw)

theorem smallest (z : Key I → Seed A B) (j : I) : D.View z j (D.least z j) where
  base := fun i k h _ hw => hw.base i k h
  selfX := fun i he k h v _ hw => hw.selfX i he k h v
  selfY := fun i he k h u _ hw => hw.selfY i he k h u
  move := fun i he k l hk hl _ hw => hw.move i he k l hk hl
  pq := fun i he k hk l hl _ hw => hw.pq i he k hk l hl
  qp := fun i he k hk l hl _ hw => hw.qp i he k hk l hl

variable {D} {j : I} {W : Space A B} {z : Key I → Seed A B} (h : D.View z j W)
    {x : ℕ → A} {y : ℕ → B} {e : Key I}
include h

theorem View.diags (hz : z e = sample x y (D.len e)) (k : ℕ) (hk : k < D.len e) :
    diag x y k ∈ W := by
  rw [← read_line _ _ hk,← hz]
  exact h.base _ _ hk

theorem View.send (hz : z e = sample x y (D.len e)) (hd : D.dest e = j) :
    rich x y (D.len e) W := by
  refine ⟨h.diags hz,fun k l hk hl => ?_⟩
  rw [← read_shift _ _ hk hl,← hz]
  exact h.move e hd k l hk hl

end Data

end Duo

end RankCompetition.TR05.Jet
