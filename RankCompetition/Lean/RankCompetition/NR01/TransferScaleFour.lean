module

public import RankCompetition.NR01.TransferScaleRepair
public import RankCompetition.NR01.TransferScaleNormalize

/-! For every width in the private-profile range, any minimum
factorization with at most three exceptional terms has a
support-identical realization over the real coefficient field.
This includes the first candidate width at order twenty-five. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n r : ℕ} {X : Fin r → Term n}

lemma normalized (hn : 0 < n) (h : Gives X) (hr : ∀ l, Regular 1 (X l)) :
    ∃ Y, Gives Y ∧ Preserves X Y ∧ Realized Y := by
  choose Y hu hv hp ht hs using fun l => realize hn (hr l)
  refine ⟨Y,?_,fun l => ⟨ht l,hs l⟩,fun l => ⟨hu l,hv l⟩⟩
  intro i j
  exact (sum_congr rfl fun l _ => hp l i j).trans (h i j)

theorem at_most_three (hn : 3 ≤ n) (hm : Exact n r) (hr : 3 ≤ r)
    (hc : 2*Incidence.room (r-3) < n) (h : Gives X) (hx : (Marked X).card ≤ 3) :
    ∃ Y, Gives Y ∧ Preserves X Y ∧ Realized Y := by
  obtain ⟨B,hB,_,hb⟩ := exists_subsuperset_card_eq (subset_univ _) hx
    (by simpa using hr)
  have hd (l) (hl : l ∈ Bᶜ) : Regular 1 (X l) := by
    by_contra hh
    exact mem_compl.mp hl (hB (mem_filter.mpr ⟨mem_univ _,hh⟩))
  obtain ⟨Z,hZ,hp,ht⟩ := repair hn h hm hb hc hd
  obtain ⟨Y,hY,hq,hs⟩ := normalized (by omega) hZ ht
  exact ⟨Y,hY,fun l => ⟨fun i => ((hq l).1 i).trans ((hp l).1 i),
    fun j => ((hq l).2 j).trans ((hp l).2 j)⟩,hs⟩

theorem remaining (hn : 3 ≤ n) (hm : Exact n r) (hr : 3 ≤ r)
    (hc : 2*Incidence.room (r-3) < n) (h : Gives X)
    {B : Finset (Fin r)} (hb : B.card ≤ 3)
    (hs : ∀ l ∉ B, ∀ i j, Known (pattern (table X)) i l j) :
    ∃ Y, Gives Y ∧ Preserves X Y ∧ Realized Y ∧
      ∀ k, Nat.Coprime k n → ∃ Z, Image k Y Z := by
  have ht : Marked X ⊆ B := by
    intro l hl
    by_contra he
    exact (mem_filter.mp hl).2 fun i j =>
      (hs l he i j).field h.entries (by omega) (Nat.coprime_one_left _)
  obtain ⟨Y,hy,hp,hd⟩ := at_most_three hn hm hr hc h ((card_le_card ht).trans hb)
  exact ⟨Y,hy,hp,hd,fun _ hk => hy.image (by omega) hk fun l i j =>
    (hd.regular l i j).change (by omega) (Nat.coprime_one_left _) hk⟩

theorem nine (hn : 17 ≤ n) (hm : Exact n 9) {X : Fin 9 → Term n} (h : Gives X) :
    (∃ Y, Gives Y ∧ Preserves X Y ∧ Realized Y) ∨ 4 ≤ (Marked X).card := by
  have ht : Incidence.room (9-3) ≤ 8 := Incidence.room_small (by decide) (by decide)
  by_cases he : (Marked X).card ≤ 3
  · exact .inl (at_most_three (by omega) hm (by decide) (by omega) h he)
  exact .inr (by omega)

end RankCompetition.NR01.Transfer.Scale
