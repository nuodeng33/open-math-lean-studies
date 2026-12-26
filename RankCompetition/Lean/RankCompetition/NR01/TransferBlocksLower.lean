module

public import RankCompetition.NR01.TransferTwoGroups
public import RankCompetition.NR01.TransferVisible

/-! The lower bound holds whenever a partition into blocks of
width at most five sevenths allows every column to use just one
block. It also holds under the corresponding linear-span test
on either side of the original factorization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {n r : ℕ} {S : Finset (Finset (Fin r))}

lemma three_from_places (hn : 3 ≤ n) (hc : n ≤ places r) : 3 ≤ r := by
  by_contra! hr
  have he : r.choose (r/2) ≤ 2 := by interval_cases r <;> decide
  exact hn.not_gt ((hc.trans ((min_le_left _ _).trans he)).trans_lt (by decide))

lemma two_groups_lower (hn : 3 ≤ n) (hr : 3 ≤ r)
    {B : Finset (Fin r)} (hb : 7*B.card ≤ 5*r) (hc : 7*Bᶜ.card ≤ 5*r)
    (he : n ≤ ∑ D ∈ ({B,Bᶜ} : Finset (Finset (Fin r))), places D.card) :
    prediction n ≤ r := by
  have ht : B.card+Bᶜ.card = r := by
    rw [card_compl,Fintype.card_fin]
    have hh := card_le_univ B
    rw [Fintype.card_fin] at hh
    omega
  have hd : B ≠ Bᶜ := by
    intro hh
    let i : Fin r := ⟨0,by omega⟩
    have hi : i ∈ B ↔ i ∈ Bᶜ := congrArg (fun T => i ∈ T) hh |>.to_iff
    rw [mem_compl] at hi
    tauto
  have hi : n ≤ places B.card + places Bᶜ.card := by
    rw [sum_pair hd] at he
    exact he
  have hg := two_bound B.card Bᶜ.card (by omega) (by omega) (by omega)
  rw [ht] at hg
  exact prediction_of_capacity hn ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hi 2)).trans hg)

theorem lower_blocks (hn : 3 ≤ n) {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (hs : SmallGroups S) (hw : ∀ j, ∃ B ∈ S, ∀ k ∉ B, v k j = 0) : prediction n ≤ r := by
  have hr := three_from_places (r := r) hn (by
    have ht := letters_sperner hn hu hv he (B := univ) (W := univ)
      (fun _ _ k hk => (hk (mem_univ k)).elim)
    simpa using ht)
  obtain ⟨B,hb,hc,ht⟩ := hs.split (by omega)
  apply two_groups_lower hn hr hb hc
  apply cover_places hn hu hv he
  intro j
  obtain ⟨C,hC,hv⟩ := hw j
  rcases ht C hC with h|h
  · exact ⟨B,by simp,fun k hk => hv k (fun hi => hk (h hi))⟩
  exact ⟨Bᶜ,by simp,fun k hk => hv k (fun hi => hk (h hi))⟩

open RankCompetition.NR01.Odd Odd.Gon

variable {p : Pair n r}

lemma Represents.extend {i} {B D : Finset (Fin r)} (h : Represents p i B) (hb : B ⊆ D) :
    Represents p i D := by
  obtain ⟨x,hx,h',he⟩ := h
  exact ⟨x,hx,fun k hk => h' k (fun hi => hk (hb hi)),he⟩

lemma pair_budget (p : Pair n r) (hn : 3 ≤ n) : 3 ≤ r := by
  have ha : ∀ i, ∃ B ∈ ({univ} : Finset (Finset (Fin r))), Represents p i B :=
    fun i => ⟨univ,by simp,p.U i,p.u_nn i,fun k hk => (hk (mem_univ _)).elim,
      p.flip.image_H i⟩
  exact three_from_places hn (by simpa using representations_places p hn ha)

theorem lower_representation (hn : 3 ≤ n) (hs : SmallGroups S)
    (h : ∀ i, ∃ B ∈ S, Represents p i B) : prediction n ≤ r := by
  have hr := pair_budget p hn
  obtain ⟨B,hb,hc,ht⟩ := hs.split (by omega)
  apply two_groups_lower hn hr hb hc
  apply representations_places p hn
  intro i
  obtain ⟨C,hC,hi⟩ := h i
  rcases ht C hC with h|h
  · exact ⟨B,by simp,hi.extend h⟩
  exact ⟨Bᶜ,by simp,hi.extend h⟩

variable [NeZero n]

theorem Pieces.lower (h : Pieces p S) (hn : 3 ≤ n) (hs : SmallGroups S) :
    prediction n ≤ r :=
  lower_representation hn hs (h.choice hn)

theorem Direct.lower (h : Direct p S) (hn : 3 ≤ n)
    (hs : ∀ B ∈ S, 7*B.card ≤ 5*r) : prediction n ≤ r :=
  h.pieces.lower hn ⟨h.1,hs⟩

theorem big_component (p : Pair n r) (hn : 3 ≤ n) (hr : r < prediction n)
    (hs : Direct p S ∨ Direct p.flip S) :
    ∃ B ∈ S, 5*r < 7*B.card := by
  by_contra! he
  exact hr.not_ge (hs.elim (fun h => h.lower hn he) (fun h => h.lower hn he))

end RankCompetition.NR01.Transfer
