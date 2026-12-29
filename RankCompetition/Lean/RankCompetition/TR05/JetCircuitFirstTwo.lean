module

public import RankCompetition.TR05.JetCircuitBalance
public import RankCompetition.TR05.JetCircuitSeparation

/-!
The local row bound when only one other source is required to contribute angular directions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

namespace Layout
variable [Fintype I] {a b : ℕ} {L : Layout I} (H : L.Valid a b r)
    {i j k : I} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)

def pairRegion (L : Layout I) (i j : I) (ha : 0 < a) (hb : 0 < b) : Region (Fin a) (Fin b) :=
  fun x y => axes (early ha 0) (early hb 0) (L.size j) x y ∨
    L.port i (early ha (L.size j)) (early hb (L.size j)) x y

def here (L : Layout I) (j : I) (ha : 0 < a) (hb : 0 < b) :=
  sample (early ha 0) (early hb 0) (L.s j)

def entry (L : Layout I) (i j : I) (ha : 0 < a) (hb : 0 < b) :=
  sample (early ha (L.size j)) (early hb (L.size j)) (L.s i)

include H hab in
theorem start_pair {z : I → Seed (Fin a) (Fin b)} (ht : L.main i = j)
    (hj : z j = L.here j ha hb) (hi : z i = L.entry i j ha hb) :
    Stock (L.least z j) (L.used a b j + (L.size i + L.primary i)) (L.pairRegion i j ha hb) := by
  have h := L.smallest z j
  have hw : L.size i + L.size j ≤ a := by simpa only [ht] using H.widths i
  have h₀ := h.here hj (early_distinct (by omega)) (early_distinct (by omega))
  rw [Fintype.card_fin,Fintype.card_fin] at h₀
  have h₁ := h.source hi (H.core i) (H.noBoth i) ht
    (early_distinct (by omega)) (early_distinct (by omega))
  exact h₀.join h₁ (fun x y u v => own_main hab (by omega) x y u v.1)

include H ha hb hab in
theorem one_source (ht : L.main i = j) (hn : ¬∃ k, L.marked k ∧ L.side k = j) :
    ∃ z : I → Seed (Fin a) (Fin b), L.burden a b r j ≤ finrank ℝ (L.least z j) := by
  have hij : i ≠ j := ht ▸ (H.different i).symm
  let z (t : I) := if t=j then L.here j ha hb else if t=i then L.entry i j ha hb else 0
  have h := start_pair H ha hb hab (z:=z) ht (by simp [z]) (by simp [z,hij])
  have hc := H.capacity i
  dsimp only at hc
  rw [ht] at hc
  have he := exact_width (a:=a) (b:=b) (L:=L) j
  refine finish_others z {i,j} ?_ h.rank ?_ ?_
  · intro t hu
    simp at hu
    simp [z,hu]
  · have hq := sum_add_sum_compl {i,j} L.size
    rw [H.count,sum_insert (by simp [hij]),sum_singleton] at hq
    rw [no_side ht hn]
    omega
  rw [no_side ht hn]
  omega

end Layout

end Circuit

end RankCompetition.TR05.Jet
