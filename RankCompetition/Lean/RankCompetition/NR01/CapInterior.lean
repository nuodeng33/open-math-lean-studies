module

public import RankCompetition.NR01.CapRectangle
public import RankCompetition.NR01.CapWeight
public import RankCompetition.NR01.CapPair

/-!
A marked bit records one possible hidden point. In a four-center packet, one point far away forces the other point to be a center.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine (code test_code code_inj code_lt code_insert)

variable {A H : Family} {U L X Y : Face} {i k : Label}
    {bs : List Chunk} {p w t : ℕ}

variable {ns : List ℕ} {j : ℕ}

theorem mark_at {x : ℕ} (h : ns[j]? = some x) (g : ℕ → Bool) :
    hit j (marked ns g) ↔ g x = true := by
  induction ns generalizing j with
  | nil => simp at h
  | cons v vs ih =>
    change hit j ((marked vs g <<< 1) ||| (if g v then 1 else 0)) ↔ _
    cases j with
    | zero =>
      simp at h
      subst v
      rw [hit,Nat.testBit_or,Nat.testBit_shiftLeft]
      cases g x <;> rfl
    | succ j =>
      have hz : ((if g v then 1 else 0) : ℕ).testBit (j+1) = false := by
        split
        · exact Bool.eq_false_iff.mpr (mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp (by omega))
        simp
      rw [hit,Nat.testBit_or,hz,Nat.testBit_shiftLeft]
      simp only [Nat.add_sub_cancel,decide_eq_true (by omega : 1 ≤ j+1),
        Bool.true_and,Bool.or_false]
      exact ih h

theorem avoids_at (h : ns[j]? = some (code X)) (U : Face) (k : ℕ) :
    hit j (avoids ns (code U) k) ↔ (X ∩ U).card < k := by
  rw [avoids,mark_at h,names_count,decide_eq_true_eq]

theorem far_not_near (hx : (X ∩ U).card < 4) : X ∉ near A U := by
  intro h
  obtain ⟨Z,hz,ha⟩ := (mem_filter.mp h).2
  apply hx.not_ge
  rw [← show (Z ∩ X).card = 4 from ha]
  exact card_le_card (fun _ hi =>
    mem_inter.mpr ⟨(mem_inter.mp hi).2,(mem_filter.mp hz).2 (mem_inter.mp hi).1⟩)

theorem out_not_block (ha : Frame A) (hx : (X ∩ U).card < 5) : X ∉ block A U := by
  intro h
  obtain ⟨hX,hs⟩ := mem_filter.mp h
  rw [inter_eq_left.mpr hs,ha.complete X hX] at hx
  exact (lt_irrefl _ hx)

theorem tetra_rule (ha : Frame A) (h : Basic40 A {X,Y}) (hs : A.card = 42) (hu : U.card = 6)
    (h₄ : (block A U).card = 4)
    (hx : (X ∩ U).card < 4) (hy : (Y ∩ U).card < 5) : False := by
  have hd : Disjoint ({X,Y} : Family) (block A U) := by
    rw [disjoint_insert_left, disjoint_singleton_left]
    exact ⟨out_not_block ha (hx.trans (by decide)),out_not_block ha hy⟩
  have hq := h.tetra _ hu h₄ hd (.inl hs)
  have hsub : ({X,Y} : Family) ∩ near A U ⊆ {Y} := by
    intro Z hz
    obtain ⟨hZ,hne⟩ := mem_inter.mp hz
    rcases mem_insert.mp hZ with rfl|hZ
    · exact (far_not_near hx hne).elim
    exact hZ
  have hle := hq.trans (card_le_card hsub)
  simp at hle

end RankCompetition.NR01.Odd.Ten.Verify
