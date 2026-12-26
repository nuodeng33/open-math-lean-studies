import RankCompetition.TR05.FanRange
import RankCompetition.TR05.FanShort

/-!
Two ways of making room for the same geometric construction.
A long alphabet permits certificate sizes polynomial in that alphabet.
Together with the binary option this gives an order threshold independent
of the absolute mode sizes at bounded ratio on thirteen leading tail modes.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n}

open Confluence.Band Bundles Fan.Alphabet

variable {i : Fin d} {a b q k l : ℕ}

theorem fan_prime (hd : 12 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hi : ∀ j, n j ≤ n i)
    (hq : q.Prime) (hk : 2*k+7 ≤ q)
    (hm : 2*k+7 ≤ (available n (univ.erase i) q).card)
    (ht : Fan.reserve (height n (univ.erase i)) ≤ q^(k+1)) :
    InfiniteMean n r ∧ FiniteAngularMean n r :=
  fan_split hd hn hr hg i hi (fun j => ⟨0,by have := hn j;omega⟩)
    (supply _ hq hk hm ht)

theorem fan_wide (hd : 12 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hi : ∀ j, n j ≤ n i)
    (hb : 1 ≤ b) (ha : 1024*b^3 ≤ a)
    (ht : 13 ≤ (available n (univ.erase i) a).card)
    (hh : height n (univ.erase i) ≤ b*a) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have hc : (univ.erase i).card+1 = d := by simpa using card_erase_add_one (mem_univ i)
  have hl := tall hn (univ.erase i)
  let p : Entry n := fun j => ⟨0,by have := hn j;omega⟩
  exact fan_split hd hn hr hg i hi p (stretch p hb ha ht (by omega) hh)

theorem fan_weight (hd : 12 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hi : ∀ j, n j ≤ n i)
    (hw : Fan.Chance (Fan.reserve (height n (univ.erase i))) (d-1)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun j => ⟨0,by have := hn j;omega⟩
  have hc : (univ.erase i).card+1 = d := by simpa using card_erase_add_one (mem_univ i)
  exact fan_split hd hn hr hg i hi p (Fan.strong p hn (by
    rwa [show (univ.erase i).card = d-1 by omega]))

theorem one_free (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (i : Fin d) (hd : 268+27*l ≤ d) (hb : ∀ j, j ≠ i → n j ≤ 2^l+1) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨u,_,hm⟩ := exists_max_image univ n ⟨i,mem_univ _⟩
  have hu : ∀ j, n j ≤ n u := fun j => hm j (mem_univ _)
  have ht (j) (hj : j ∈ univ.erase u) : n j ≤ 2^l*1 + 1 := by
    rw [mul_one]
    by_cases he : u=i
    · exact hb j (fun e => (mem_erase.mp hj).1 (e.trans he.symm))
    exact (hu j).trans (hb u he)
  have he := bounded (S:=univ.erase u) ht
  rw [mul_one,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at he
  exact fan_weight (by omega) hn hr hg hu (Fan.binary_bound (by omega) he)

theorem fan_tail (hd : 1277+105*l ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hi : ∀ j, n j ≤ n i)
    (ht : 13 ≤ (available n (univ.erase i) a).card)
    (hh : height n (univ.erase i) ≤ (univ.erase i).card*2^l*a) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have hc : (univ.erase i).card+1 = d := by simpa using card_erase_add_one (mem_univ i)
  let p : Entry n := fun j => ⟨0,by have := hn j;omega⟩
  exact fan_split (by omega) hn hr hg i hi p (Fan.from_ratio p hn (by omega) ht hh)

theorem fan_ratio (hd : 1277+105*l ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (hi : ∀ j, n j ≤ n i)
    (ht : 13 ≤ (available n (univ.erase i) a).card)
    (hm : ∀ j, j ≠ i → n j ≤ 2^l*a + 1) :
    InfiniteMean n r ∧ FiniteAngularMean n r :=
  fan_tail hd hn hr hg hi ht (bounded fun j hj => hm j (mem_erase.mp hj).1)

end RankCompetition.TR05
