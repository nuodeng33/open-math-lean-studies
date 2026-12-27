module

public import RankCompetition.NR01.GaleTenReplaySound
public import RankCompetition.NR01.GaleTenStored

/-!
# The remaining cases at order forty
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Forty

theorem small40 {d S : ℕ} {X Y : Finset (Fin 10)} {u : Face → Fin 40}
    (h : Listed d S (Nine.code X) (Nine.code Y)) :
    ¬ Evidence (maskSets d S) {X,Y} u := by
  intro E
  simp only [Listed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨_,hS⟩,_⟩,_⟩,he⟩ := h
  let k := key d S (Nine.code X) (Nine.code Y)
  obtain ⟨a,ha⟩ := Check.replayed (slot k) (Nat.zero_le _) (Nat.mod_lt _ (by decide))
  change entry (slot k) = k at he
  rw [he] at ha
  exact Check.no_key E hS ha

end RankCompetition.NR01.Odd.Ten.Forty
