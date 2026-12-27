module

public import RankCompetition.NR01.GaleChord
public import RankCompetition.NR01.GaleBasis
public import RankCompetition.NR01.GaleFlagTimeline

/-!
In any rotation, two opposite weak sign constraints cannot alternate four times.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice Filter Topology

variable {V W : Submodule ℝ E} {x y u v c b z : E}

namespace Cycle
variable {L : ℕ} [NeZero L] (C : Cycle V W u v b c L)

theorem chord_four (ha : Anchor V u b) (hb : Anchor W v c)
    {i j k l : Fin L} (hij : i < j) (hjk : j < k) (hkl : k < l) (o : Fin L) :
    Stripe (C.chord (o+i) (o+k)) (C.chord (o+j) (o+l)) b
      (C.Y (o+i)).val (C.Y (o+j)).val (C.Y (o+k)).val (C.Y (o+l)).val := by
  have h₁ : 0 < (o+j-(o+i)).val ∧ (o+j-(o+i)).val < (o+k-(o+i)).val ∧
      (o+k-(o+i)).val < (o+l-(o+i)).val := by
    simp only [add_sub_add_left_eq_sub,delta]
    split_ifs <;> omega
  have h₂ : 0 < (o+k-(o+j)).val ∧ (o+k-(o+j)).val < (o+l-(o+j)).val ∧
      (o+l-(o+j)).val < (o+i-(o+j)).val := by
    simp only [add_sub_add_left_eq_sub,delta]
    split_ifs <;> omega
  exact ⟨C.chord_left _ _,(C.chord_side h₁.1 h₁.2.1).1,C.chord_right _ _,
    (C.chord_side (h₁.1.trans h₁.2.1) h₁.2.2).2,
    (C.chord_side (h₂.1.trans h₂.2.1) h₂.2.2).2,C.chord_left _ _,
    (C.chord_side h₂.1 h₂.2.1).1,C.chord_right _ _,
    C.y_pos ha hb _,C.y_pos ha hb _,C.y_pos ha hb _,C.y_pos ha hb _⟩

theorem forbids (ha : Anchor V u b) (hb : Anchor W v c)
    (hV : finrank ℝ V = 6) (hW : finrank ℝ W = 6) (hf : Perp V ≤ W)
    (hg : General W) (hz : z ∈ V) (hne : z ≠ 0) (ht : (support z).card ≤ 6)
    {i j k l : Fin L} (hij : i < j) (hjk : j < k) (hkl : k < l) (o : Fin L)
    (h₁ : 0 ≤ weight z (C.Y (o+i)).val) (h₂ : weight z (C.Y (o+j)).val ≤ 0)
    (h₃ : 0 ≤ weight z (C.Y (o+k)).val) (h₄ : weight z (C.Y (o+l)).val ≤ 0) :
    False := by
  have h (t : Fin L) : (C.Y t).val ∈ W :=
    ((hb.feasible _).mp (C.Y t).property.1).1
  exact hne ((C.chord_four ha hb hij hjk hkl o).no_alternation
    (h _) (h _) (h _) (h _) (C.chord_mem ha _ _) (C.chord_mem ha _ _) ha.1
    hV hW hf hg hz ht h₁ h₂ h₃ h₄)

end Cycle

end RankCompetition.NR01.Gale.Flag
