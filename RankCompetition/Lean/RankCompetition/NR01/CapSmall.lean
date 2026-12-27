module

public import RankCompetition.NR01.CapConflict
public import RankCompetition.NR01.CapPair
public import RankCompetition.NR01.TransferTenCandidates

/-!
Soundness of the two batch checks for forty vertices. The decision procedure for a list of witnesses checks coverage of all enabled positions.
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

theorem accounted {f : ℕ → ℕ → ℕ → ℕ → ℕ} {xs : List ℕ}
    (hc : (decide (bs.length ≤ 32) && ((anyBit xs (claim f) &&& full bs) == full bs)))
    (hw : w ∈ bs.flatMap unpackBlock) :
    ∃ t, BitRow bs w t ∧ ∃ q, hit t (claim f q) := by
  rw [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨i,_,hi⟩ := bitrow_of_mem (w:=w) hc.1 hw
  have h : hit i (anyBit xs (claim f) &&& full bs) := by rw [hc.2];exact hi.active
  obtain ⟨q,_,hq⟩ := hit_any.mp (hit_both.mp h).1
  exact ⟨i,hi,q,hq⟩

def Fewer (p : ℕ) := ∀ w ∈ candidates p 40, (maskSets p w).card = 40 →
  Frame (maskSets p w) → ∀ H, ¬ Rules39 (maskSets p w) H

def FullOrder (p : ℕ) := ∀ w ∈ candidates p 40, (maskSets p w).card = 40 →
  Frame (maskSets p w) → ∀ H, ¬ Basic40 (maskSets p w) H

theorem verified39 {xs : List ℕ} (hc : check39 p (blocks p 40) xs) : Fewer p := by
  intro w hw hs ha H h
  obtain ⟨i,hi,q,hq⟩ := accounted (f:=joint p (blocks p 40)) (xs:=xs) hc hw
  obtain ⟨X,rfl⟩ := Finset.card_eq_one.mp (show H.card = 1 by have := h.size; omega)
  exact joint_excludes hi ha h _ _ _ _ hq

theorem verified40 {xs : List ℕ} (hc : check40 p (blocks p 40) xs) : FullOrder p := by
  intro w hw hs ha H h
  obtain ⟨i,hi,q,hq⟩ := accounted (f:=conflict p (blocks p 40)) (xs:=xs) hc hw
  have he : H = ∅ := card_eq_zero.mp (by have := h.size; omega)
  subst H
  exact conflict_excludes hi ha h _ _ _ _ hq

end RankCompetition.NR01.Odd.Ten.Verify
