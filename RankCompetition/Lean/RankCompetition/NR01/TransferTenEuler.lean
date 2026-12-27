module

public import RankCompetition.NR01.TransferTenSmall

/-! A connected finite graph has at least one fewer edge
than vertices. We count both orientations of each edge. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.Peel
open RankCompetition.NR01.Odd.Slice

open CapGeometry

variable {A B : NineSets} {X Y Z T : Atom}

def degreeSum (A : NineSets) := ∑ Y ∈ A, (near A Y).card

lemma add_degree (hx : X ∉ A) (hc : X.card = 5) :
    degreeSum (insert X A) = degreeSum A + 2 * (near A X).card := by
  have hn : near (insert X A) X = near A X := by
    ext Y
    rw [mem_near,mem_near,mem_insert]
    exact ⟨fun h => ⟨h.1.resolve_left (h.2.ne hc).symm,h.2⟩,fun h => ⟨.inr h.1,h.2⟩⟩
  have hh (Y) (_ : Y ∈ A) : (near (insert X A) Y).card =
      (near A Y).card + if Adj X Y then 1 else 0 := by
    by_cases hy : Adj X Y
    · have he : near (insert X A) Y = insert X (near A Y) := by
        ext Z
        rw [mem_near,mem_insert,mem_insert,mem_near]
        exact ⟨fun h => h.1.imp_right (fun h' => ⟨h',h.2⟩),by
          rintro (rfl|⟨h,h'⟩)
          · exact ⟨.inl rfl,hy.symm⟩
          exact ⟨.inr h,h'⟩⟩
      rw [he,card_insert_of_notMem (by simp [hx]),ite_eq_left hy]
    have he : near (insert X A) Y = near A Y := by
      ext Z
      rw [mem_near,mem_insert,mem_near]
      refine ⟨?_,fun h => ⟨.inr h.1,h.2⟩⟩
      rintro ⟨rfl|h,h'⟩
      · exact False.elim (hy h'.symm)
      exact ⟨h,h'⟩
    rw [he,ite_eq_right hy,add_zero]
  rw [degreeSum,sum_insert hx,hn,sum_congr rfl hh,sum_add_distrib,← card_filter]
  change (near A X).card + (degreeSum A + (near A X).card) = _
  omega

lemma even_degree (h : Complete A) : Even (degreeSum A) := by
  induction A using Finset.induction_on with
  | empty => simp [degreeSum]
  | @insert X A hn ih =>
    rw [add_degree hn (h _ (mem_insert_self _ _))]
    exact (ih (fun _ hy => h _ (mem_insert_of_mem hy))).add (even_two_mul _)

lemma grow (h : Complete A) (hc : Connected A) {B : NineSets} (hs : B ⊆ A) (hb : B.Nonempty) :
    degreeSum B + 2 * A.card ≤ degreeSum A + 2 * B.card := by
  by_cases he : B = A
  · rw [he]
  obtain ⟨X,hx,hn⟩ := (ssubset_iff_of_subset hs).mp (show B ⊂ A from
    ⟨hs,fun h => he (Subset.antisymm hs h)⟩)
  obtain ⟨Y,hy,Z,hz,hz',he'⟩ := exists_adjacent hc hs hb hx hn
  have step : (insert Z B).card = B.card + 1 := card_insert_of_notMem hz'
  have hl : 0 < (near B Z).card := card_pos.mpr ⟨Y,mem_near.mpr ⟨hy,he'.symm⟩⟩
  have hsub := insert_subset hz hs
  have hle := card_le_card hsub
  have hh := grow h hc hsub (insert_nonempty _ _)
  rw [step,add_degree hz' (h _ hz)] at hh
  omega
termination_by A.card - B.card
decreasing_by omega

lemma degree_low (h : Complete A) (hc : Connected A) (ha : A.Nonempty) :
    2 * A.card ≤ degreeSum A + 2 := by
  obtain ⟨X,hx⟩ := ha
  have he := grow h hc (singleton_subset_iff.mpr hx) (singleton_nonempty _)
  rw [card_singleton] at he
  omega

lemma closed_cycle (h : Complete A) (hc : Connected A) (ha : A.Nonempty)
    (hx : X ∉ A) (hx' : X.card = 5) (hy : 2 ≤ (near A X).card)
    (hl : ∀ Y ∈ insert X A, (near (insert X A) Y).card ≤ 2) :
    ∀ Y ∈ insert X A, (near (insert X A) Y).card = 2 := by
  have he := degree_low h hc ha
  have hq : 2 * (insert X A).card ≤ degreeSum (insert X A) := by
    rw [card_insert_of_notMem hx,add_degree hx hx']
    omega
  intro Y hY
  refine (hl Y hY).antisymm ?_
  by_contra! ht
  have hsum : degreeSum (insert X A) < ∑ _Z ∈ insert X A, 2 :=
    sum_lt_sum hl ⟨Y,hY,ht⟩
  rw [sum_const,smul_eq_mul] at hsum
  omega

end RankCompetition.NR01.Odd.Ten.Peel
