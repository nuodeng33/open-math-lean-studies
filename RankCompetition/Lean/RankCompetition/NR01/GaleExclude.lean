module

public import RankCompetition.NR01.GaleLookup

/-!
Any pattern would furnish a chain for the verified table. The only extra condition on the initial support is minimality for a single key.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

variable {z : Roster} {f : Fin 25 → Face} {q i j k m : ℕ}

theorem Pattern.chain (h : Pattern z f) (hv : valid z q) :
    Chain (tape z q) (index z f) := by
  refine ⟨fun _ hl => lt_of_lt_of_le (h.at_index hl).1 (valid_low hv),h.index_inj,?_,?_⟩
  · intro i k hi hk
    exact h.old_edge hv hi hk
  intro m a b i k hm hab hb hi hk hx hy hh hz
  have ha := first_tape hm hx
  have ht := second_tape hm hy
  rw [h.edge_eq (by omega)] at ha
  rw [h.edge_eq (by omega)] at ht
  have hl : unpack (column q m) ⊆ change f ⟨i,by omega⟩ := by
    rcases hh with hh|hh
    · rw [← h.edge_eq]
      exact first_tape hm hh
    have hh' := (first_tape hm hh).trans (h.singleton_below (by omega) (by omega))
    exact hh'
  have he := (second_tape hm hz).trans (h.singleton_below hk (by omega))
  exact h.cut_order hv hm _ _ _ _ hab hb (show i < k-1 by omega) ha ht hl he

theorem excluded {n : ℕ} (hn : z.size = n) (hv : valid z q)
    (h : NoChain (tape z q) n) : ¬ Occurs z := by
  intro ho
  obtain ⟨f,hf,hmin⟩ := ho (findFace z)
  apply h _ (hf.chain hv)
  intro i hi
  refine ⟨?_,(hf.at_index hi).1.trans_eq hn⟩
  simp only [index,dite_eq_left hi,dite_eq_left (show 0 < 25 by decide)]
  exact hmin ⟨i,hi⟩

end RankCompetition.NR01.Gale
