module

public import RankCompetition.TR05.BandFrame
public import RankCompetition.TR05.BandBounds
public import RankCompetition.TR05.BandSeed

/-!
Arithmetic certificates for a succession of splits. The initial
certificate concerns the bottom product only. Each additional mode
can have any size and consumes just two columns per external pair.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

open RankCompetition.TR05.Group.Block RankCompetition.TR05.Group.Growth
variable {d k q : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} {i : Fin d}

def height (n : Fin d → ℕ) (S : Finset (Fin d)) := ∑ i ∈ S, (n i - 1)
def size (n : Fin d → ℕ) (S : Finset (Fin d)) := ∏ i ∈ S, n i

theorem one (p : Full n) (hn : ∀ i, 2 ≤ n i) (hd : 3 ≤ S.card) :
    Fits (chart p S) 1 := by
  let x := Mixed.seed p S
  have hx : Nonvanishing x.1 := by intro i j;exact one_ne_zero
  refine ⟨fun _ => Mixed.place p x,?_⟩
  intro w hw
  rw [Fin.sum_univ_one] at hw
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  apply Mixed.convert_kernel p hx
  apply Mixed.seed_injective p hn hd
  rw [map_zero]
  exact (Mixed.convert_apply p hx (w 0)).trans hw

inductive Route (n : Fin d → ℕ) : Finset (Fin d) → ℕ → Prop where
  | first {S : Finset (Fin d)} (hd : 3 ≤ S.card) : Route n S 1
  | drop {S : Finset (Fin d)} {k q : ℕ} (hk : k ≤ q) (prev : Route n S q) : Route n S k
  | start {S : Finset (Fin d)} {k : ℕ} (hd : 3 ≤ S.card)
      (hs : (k - 1 + height n S)*(2 * height n S + 1) < size n S) : Route n S k
  | lift {S : Finset (Fin d)} {k q : ℕ} {i : Fin d} (hi : i ∉ S) (hq : k ≤ n i * q) (ha : 0 < height n S)
      (hm : k * 2 + q * (2 * height n S - 1) ≤ size n S)
      (prev : Route n S q) : Route n (insert i S) k

theorem Route.sound (h : Route n S k) (p : Full n) (hn : ∀ i, 2 ≤ n i) :
    Fits (chart p S) k := by
  induction h with
  | first hd => exact one p hn hd
  | drop hk _ ih => exact ih.down hk
  | @start S k hd hs =>
    exact seed p hn hd (by rw [Height,card_coord,card_cell];exact hs)
  | @lift S k q i hi hq ha hm _ ih =>
    exact balanced (Insert.frame p S i hi) (by have := hn i; omega) hq ih
      (by rw [card_coord];exact ha) (by rw [card_coord,card_cell];exact hm)

end RankCompetition.TR05.Confluence.Band
