module

public import LogRank.RootTablePanel

/-! A hard restriction has the spectral obstruction on both orientations of the same Boolean table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

omit [Fintype I] in
theorem obstruction (hr : (commMatrix f).rank ≤ r)
    (hu : 8 ≤ u) (hh : height r ≤ u) (hq : 0 < q) (hk : 0 < k)
    (hk' : k^2+1 ≤ u) (hv : fee q r ≤ u) (hb : rounds r*b ≤ u)
    (hn : 8192*u^4 < detCommComplexity f) :
    ∃ (L J : Type) (_ : Fintype L) (_ : Fintype J) (_ : Nonempty L) (_ : Nonempty J)
      (l : L ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
      Resistant g b q k u ∧ Resistant (Function.swap g) b q k u := by
  by_contra h
  apply hn.not_ge
  apply ColumnCost.run hr hu hh
  intro L J _ _ _ _ l e
  let g := fun i j => f (l i) (e j)
  have hg : (commMatrix g).rank ≤ r := (rank_pullInputs f l e).trans hr
  have hs : (commMatrix (Function.swap g)).rank ≤ r := by
    change ((commMatrix g)ᵀ).rank ≤ _
    rwa [rank_transpose]
  change ColumnCost.Affordable g u ∨ ColumnCost.Affordable (Function.swap g) u
  by_contra! he
  exact h ⟨L,J,inferInstance,inferInstance,inferInstance,inferInstance,l,e,
    panel hg hq hk hk' hv hb he.1,panel hs hq hk hk' hv hb he.2⟩

omit [Fintype I] in
theorem protocol (hr : (commMatrix f).rank ≤ r)
    (hu : 8 ≤ u) (hh : height r ≤ u) (hq : 0 < q) (hk : 0 < k)
    (hk' : k^2+1 ≤ u) (hv : fee q r ≤ u) (hb : rounds r*b ≤ u)
    (h : ∀ {L J : Type} [Fintype L] [Fintype J] [Nonempty L] [Nonempty J]
      (l : L ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
      ¬ (Resistant g b q k u ∧ Resistant (Function.swap g) b q k u)) :
    detCommComplexity f ≤ 8192*u^4 := by
  by_contra! hx
  obtain ⟨L,J,_,_,_,_,l,e,hg⟩ := obstruction hr hu hh hq hk hk' hv hb hx
  exact h l e hg

end LogRank.RootTable
