module

public import RankCompetition.NR01.GaleTenStrike
public import RankCompetition.NR01.GaleTenSingles

/-!
# The remaining cases at order thirty-nine
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.ThirtyNine

theorem small39 {d S : ℕ} {X Y Z : Face}
    (h : Listed d S (Nine.code X) (Nine.code Y) (Nine.code Z)) :
    ¬ Rules39 (maskSets d S) {X,Y,Z} := by
  intro R
  simp only [Listed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hd,hS⟩,hxy⟩,hyz⟩,_⟩,he⟩ := h
  let k := key d S (Nine.code X) (Nine.code Y) (Nine.code Z)
  obtain ⟨v,hv⟩ := replayed (slot k) (Nat.zero_le _) (Nat.mod_lt _ (by decide))
  change entry (slot k) = k at he
  rw [he] at hv
  exact no_single_key hd hS hxy hyz R hv

end RankCompetition.NR01.Odd.Ten.ThirtyNine
