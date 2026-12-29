module

public import RankCompetition.TR05.JetCount
public import RankCompetition.TR05.JetTranspose
public import RankCompetition.TR05.JetOrdinary

/-!
A dimension test using only the ordinary tangent spaces of the complementary tensor product.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d r : ℕ} {n : Fin d → ℕ} {i : Fin d} {S : Finset (Fin d)}

theorem plan_frame (p : Full n) (hi : i ∉ S)
    (hn : 2 ≤ n i) (hh : 0 < ∑ j ∈ S, (n j - 1)) (hr : 2 ≤ r)
    (ha : r*(n i + ∑ j ∈ S, (n j-1)) ≤ n i * ∏ j ∈ S, n j)
    (ho : Ordinary (chart p S) (whole r (n i)+1))
    (hc : r + (whole r (n i)+1)*((∑ j ∈ S, (n j-1))-1) + 1 ≤ ∏ j ∈ S, n j) :
    ∃ b : Option (Fin (whole r (n i))) → ℕ, (∀ j, 0 < b j) ∧
      (∑ j, b j) = r ∧ FullFrame (chart p (insert i S)) b := by
  obtain ⟨s,hs,h₁,he⟩ := split_count (by omega : 0 < n i) hr
  obtain ⟨c,hc'⟩ := places (f:=whole r (n i)) hs h₁ (∑ j ∈ S, (n j-1)) (∏ j ∈ S, n j)
    hh (by rw [← he];exact ha) (by rw [← he];exact hc)
  let D := assignRows hs h₁ c
  refine ⟨widths (n i) s,?_,widths_sum.trans he.symm,add_by_placement p hi D hh ?_ hc'⟩
  · rintro (_|j)
    · exact hs
    exact Nat.lt_of_lt_of_le hs h₁
  intro a
  exact ho.down ((card_le_univ _).trans (by rw [Fintype.card_option,Fintype.card_fin]))

end RankCompetition.TR05.Jet
