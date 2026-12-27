module

public import RankCompetition.NR01.TransferTenEuler

/-! Every vertex of a connected two-regular graph can be removed
without separating the remaining vertices. A smaller cycle
inside a connected graph also certifies this for each of its
vertices that has no other neighbors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.Peel
open RankCompetition.NR01.Odd.Slice

open CapGeometry

variable {A B : NineSets} {X Y Z T : Atom}

lemma circle_tip (h : Complete A) (hc : Connected A) (hr : ∀ Y ∈ A, (near A Y).card = 2)
    (hx : X ∈ A) : Tip A X := by
  by_contra hn
  obtain ⟨B,hB⟩ := branch_of_no_tip hx (hr X hx).le hn
  obtain ⟨Y,hy,hY⟩ := hB.one_port hc
  obtain ⟨Z,hz,hZ⟩ := hB.adjacent hc
  have hy' : Y ∈ near A X := hY Z hz (mem_near.mp hZ).2 ▸ hZ
  have hw (W : Atom) (hw : W ∈ B) :
      (near A W).card = (near B W).card + if W = Y then 1 else 0 := by
    by_cases he : W = Y
    · subst W
      have he' : near A Y = insert X (near B Y) := by
        ext V
        rw [mem_near,mem_insert,mem_near]
        constructor
        · rintro ⟨hV,hYV⟩
          exact or_iff_not_imp_left.mpr fun e => ⟨hB.stop Y hy V hV hYV e,hYV⟩
        rintro (rfl|⟨hv,hv'⟩)
        · exact ⟨hx,(mem_near.mp hy').2.symm⟩
        exact ⟨hB.sub hv,hv'⟩
      rw [he',card_insert_of_notMem (by simp [hB.away]),ite_eq_left rfl]
    have he' : near A W = near B W := by
      refine Subset.antisymm ?_ (near_le hB.sub _)
      intro V hv
      obtain ⟨hV,hWV⟩ := mem_near.mp hv
      have hn' : V ≠ X := fun eq => he (hY W hw (by rw [← eq];exact hWV.symm))
      exact mem_near.mpr ⟨hB.stop W hw V hV hWV hn',hWV⟩
    rw [he',ite_eq_right he,add_zero]
  have hb : ∑ _W ∈ B, 2 = degreeSum B + 1 := by
    have hg : ∑ W ∈ B, (near A W).card = ∑ _W ∈ B, 2 :=
      sum_congr rfl fun W hW => hr W (hB.sub hW)
    rw [← hg,sum_congr rfl hw,sum_add_distrib,degreeSum]
    simp [hy]
  obtain ⟨u,hu⟩ := even_degree (show Complete B from fun _ hv => h _ (hB.sub hv))
  rw [sum_const,smul_eq_mul] at hb
  omega

def Covered (A : NineSets) (X : Atom) := ∃ B ⊆ A, X ∈ B ∧
  Connected B ∧ ∀ Y ∈ B, (near B Y).card = 2

lemma Covered.mono (h : Covered A X) (hs : A ⊆ B) : Covered B X := by
  obtain ⟨C,hc,hr⟩ := h
  exact ⟨C,hc.trans hs,hr⟩

lemma Covered.tip (h : Covered A X) (hc : Connected A) (hs : Complete A)
    (hd : (near A X).card ≤ 2) : Tip A X := by
  obtain ⟨B,hB,hx,hc',hr⟩ := h
  have ht := circle_tip (fun _ hy => hs _ (hB hy)) hc' hr hx
  have he : near B X = near A X :=
    eq_of_subset_of_card_le (near_le hB _) (hd.trans_eq (hr X hx).symm)
  refine ⟨hB hx,hd,connected_erase hc ?_⟩
  intro g hg Y hy Z hz
  have hp {Y} (hY : Y ∈ near (A.erase X) X) : Y ∈ B.erase X := by
    have hy' := near_le (erase_subset X A) X hY
    rw [← he] at hy'
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_near.mp hY).1).1,(mem_near.mp hy').1⟩
  exact ht.2.2 g (hg.sub (erase_subset_erase X hB)) Y (hp hy) Z (hp hz)

lemma tip_leaf (h : Connected A) (hx : X ∈ A) (hd : (near A X).card ≤ 1) : Tip A X := by
  refine ⟨hx,by omega,connected_erase h ?_⟩
  intro g _ Y hy Z hz
  exact congrArg g (card_le_one.mp hd Y (near_le (erase_subset X A) X hy)
    Z (near_le (erase_subset X A) X hz))

end RankCompetition.NR01.Odd.Ten.Peel
