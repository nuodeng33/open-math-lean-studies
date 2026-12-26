import RankCompetition.TR05.ConfluentTest
import RankCompetition.TR05.Certified
import RankCompetition.TR05.BandThreshold

/-!
Split off a mode and use the same tail witnesses in all the coefficient
rows. These conclusions use exactly the induced-volume model.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n}

open Confluence Confluence.Band Pair.Block

theorem routed (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r)
    (hs : Route n univ ((r+1)/2)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun j => ⟨0,by have := hn j;omega⟩
  let P := Fin (r/2)
  let Y := Fin (r%2)
  let e : P ⊕ P ⊕ Y ≃ Fin r :=
    Fintype.equivFinOfCardEq (by simp only [P,Y,Fintype.card_sum,Fintype.card_fin]; omega)
  let f : P ⊕ Y ≃ Fin ((r+1)/2) :=
    Fintype.equivFinOfCardEq (by simp only [P,Y,Fintype.card_sum,Fintype.card_fin]; omega)
  have hp : (univ : Finset P).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨y,hy⟩ := (hs.sound p hn).good f
  obtain ⟨x,hx⟩ := unrestricted_tangents p (by omega) (fun i => lt_of_lt_of_le
    (by decide : 0 < 2) (hn i)) hr hg
  obtain ⟨i,_,z,hz⟩ := one_pair (chart p univ) hp
    (ordinary_injective e (chart p univ) x hx) hy
  obtain ⟨a,b,w,hab,ht,hw⟩ := slot_test e i z hz
  exact ⟨Pair.infinite_of_test hd hn hr hg hab ht hw,Pair.angular hd hn hr hg⟩

theorem split_axis (hd : 4 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (i : Fin d)
    (he : Enough (n i) (height n (univ.erase i)) (size n (univ.erase i))) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have ha := ambient (by omega) hn hr hg
  apply routed (by omega) hn hr hg
  have hi : i ∉ univ.erase i := notMem_erase _ _
  have hs : 3 ≤ (univ.erase i).card := by simp;omega
  have hc := hn i
  have hh : 0 < height n (univ.erase i) := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ.erase i).card by omega)
    exact lt_of_lt_of_le (show 0 < n j - 1 by have := hn j;omega)
      (single_le_sum (f:=fun l => n l - 1) (fun _ _ => Nat.zero_le _) hj)
  have hp : n i + height n (univ.erase i) = 1 + ∑ j, (n j - 1) := by
    unfold height
    rw [← add_sum_erase _ _ (mem_univ i)]
    omega
  have hm : n i * size n (univ.erase i) = ∏ j, n j :=
    mul_prod_erase _ _ (mem_univ i)
  have h := Confluence.Band.complete hi hs (show 0 < n i by omega) hh hr
    (by rw [hp,hm]; exact ha) he
  rwa [insert_erase (mem_univ i)] at h

/-- Numerical sufficient thresholds valid for every admissible rank. -/
theorem uniform {a : ℕ} (hn : ∀ i, n i = a) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r)
    (h : (4 ≤ d ∧ 70 ≤ a) ∨ (5 ≤ d ∧ 12 ≤ a) ∨ (6 ≤ d ∧ 6 ≤ a) ∨
      (7 ≤ d ∧ 5 ≤ a) ∨ (8 ≤ d ∧ 4 ≤ a) ∨ (9 ≤ d ∧ 3 ≤ a)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have hd : 4 ≤ d := by omega
  let i : Fin d := ⟨0,by omega⟩
  apply split_axis hd (fun j => by rw [hn];omega) hr hg i
  have he : Enough a ((d-1)*(a-1)) (a^(d-1)) := by
    rcases h with h|h|h|h|h|h
    · exact Band.four h.2 (by omega)
    · exact Band.five h.2 (by omega)
    · exact Band.six h.2 (by omega)
    · exact Band.seven h.2 (by omega)
    · exact Band.eight h.2 (by omega)
    exact Band.nine h.2 (by omega)
  simpa [height,size,hn] using he

end RankCompetition.TR05
