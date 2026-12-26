module

public import RankCompetition.NR01.TransferSeparation
public import RankCompetition.NR01.TransferSlopes

/-! A rank obstruction for arbitrary products of simplices with
one vertex and its neighbors projected to the circumscribed circle.
No injectivity of boundary fibers, lower bound on visible density,
or restriction on block sizes is required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Slice Quadratic

variable {n r : ℕ} [NeZero n] {p : Pair n r} {S : Finset (Finset (Fin r))}

namespace SimplexBlocks

variable (hs : SimplexBlocks p S) (x : LiftVertices p)

lemma two_slopes (hu : UnitStar p x) {D} (hd : D ∈ S) (hd' : D.card = 3)
    (hi : Set.InjOn (hs.pointSymbol x) D) :
    ∃ i ∈ D, ∃ k ∈ D, hs.ax x i ≠ 0 ∧ hs.ax x k ≠ 0 ∧
      hs.bx x i / hs.ax x i ≠ hs.bx x k / hs.ax x k := by
  obtain ⟨d,hd₀,hd₁⟩ := hs.missing x hd
  have he : 1 < (D.erase d).card := by rw [card_erase_of_mem hd₀,hd'];decide
  obtain ⟨i,hi',k,hk,hne⟩ := one_lt_card.mp he
  obtain ⟨hi₀,hi₁⟩ := mem_erase.mp hi'
  obtain ⟨hk₀,hk₁⟩ := mem_erase.mp hk
  have ha (l) (hl : l ∈ D) (hne : l ≠ d) : hs.pointSymbol x l ≠ (0,0) := by
    rw [← hs.point_origin x d hd₁]
    exact fun h => hne (hi hl hd₀ h)
  exact ⟨i,hi₁,k,hk₁,slope_diff (hs.point_circle x hu i) (hs.point_circle x hu k)
    (ha _ hi₁ hi₀) (ha _ hk₁ hk₀) (fun h => hne (hi hi₁ hk₁ h))⟩

lemma incomplete (hn : 3 ≤ n) (hu : UnitStar p x) :
    Incomplete p S (hs.pointSymbol x) := by
  intro D hd E he _ hd' he' hinj hinj' hf
  obtain ⟨i,hi,k,hk,hi',hk',hik⟩ := hs.two_slopes x hu hd hd' hinj
  obtain ⟨j,hj,l,hl,hj',hl',hjl⟩ := hs.two_slopes x hu he he' hinj'
  have hz (a) (ha : a ∈ D) (b) (hb : b ∈ E) :
      interaction (hs.ax x) (hs.bx x) (hs.rate x) a b = 0 := by
    obtain ⟨y,hy,ha',hb'⟩ := hf a ha b hb
    exact hs.cost_vanish x hn hu hy ((hs.weight_ne x y a).mpr ha') ((hs.weight_ne x y b).mpr hb')
  have hr := hs.rate_eq x ((hs.owner_eq hd hi).trans (hs.owner_eq hd hk).symm)
  have hs' := hs.rate_eq x ((hs.owner_eq he hj).trans (hs.owner_eq he hl).symm)
  exact (slope_rectangle hr hs' hi' hj' hk' hl'
    (hz i hi j hj) (hz i hi l hl) (hz k hk j hj) (hz k hk l hl)).elim hik hjl

include hs in
theorem lower_star (hn : 3 ≤ n) (hu : UnitStar p x) : prediction n ≤ r :=
  hs.lower_symbols (hs.pointSymbol x) hn (hs.separates x hn hu) (hs.incomplete x hn hu)

include hs in
theorem interior_neighbor (hn : 3 ≤ n) (hr : r < prediction n) (hx : deficit p x = 0) :
    ∃ y, (act p x \ act p y).card = 1 ∧ 0 < deficit p y := by
  have h : ¬UnitStar p x := fun hu => hr.not_ge (hs.lower_star x hn hu)
  unfold UnitStar at h
  push Not at h
  obtain ⟨y,hy,hy'⟩ := h
  have hne : (act p x \ act p y).card ≠ 0 := by
    intro e
    have he := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp e)
    have he' : x = y := Subtype.ext (x.property.unique y.property.1.1 he)
    exact hy' (he' ▸ hx)
  exact ⟨y,by omega,(deficit_nonneg hn p y).lt_of_ne hy'.symm⟩

end SimplexBlocks
end RankCompetition.NR01.Transfer
