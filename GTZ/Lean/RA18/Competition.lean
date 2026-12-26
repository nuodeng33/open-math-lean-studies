module

public import RA18.Repair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exact price of omitting row sets in the ambient operator metric. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Finset StructureCompetition
open scoped Matrix.Norms.L2Operator

namespace RA18

variable {n r : ℕ}

theorem choice_card (n r : ℕ) : Fintype.card (Choice n r) = n.choose r := by
  simpa only [Fintype.card_fin] using Fintype.card_finset_len (α := Fin n) r

theorem choice_exists (hr : r ≤ n) : Nonempty (Choice n r) :=
  Fintype.card_pos_iff.mp ((choice_card n r).symm ▸ Nat.choose_pos hr)

theorem frames_nonempty (hr : r ≤ n) : (frames n r).Nonempty := by
  obtain ⟨I⟩ := choice_exists hr
  exact ⟨_,embed_frame I⟩

/-- Every nonempty proper menu has exactly the full repair cost. -/
theorem menu_misses (d : ℝ) (hd : 0 ≤ d) (T : Finset (Choice n r))
    (hT : T.Nonempty) (I : Choice n r) (hi : I ∉ T) :
    menuErr (accept d) (frames n r) T hT = d := by
  have hc := compact_frames n r
  have hn : (frames n r).Nonempty := ⟨_,embed_frame I⟩
  refine le_antisymm ((menuErr_le_iff _ hn T hT d hc).mpr fun A _ => ?_)
    (le_trans ?_ (menuPointErr_le_menuErr (accept d) hc T hT (embed_frame I)))
  · obtain ⟨J,hJ⟩ := hT
    exact (inf'_le (fun j => strategyErr (accept d) j A) hJ).trans (cost_le d hd _ _)
  · refine le_inf' hT _ fun J hJ => ?_
    exact (full_cost_other d hd I J (by rintro rfl; contradiction)).ge

/-- Applying the finite-family attainment theorem to the actual row strategies.
The threshold d places no restriction on the unselected rows of a repair. -/
theorem incomplete (hr : r ≤ n) (d : ℝ) (hd : 0 ≤ d) {j : ℕ}
    (hp : 1 ≤ j) (hj : j < n.choose r) :
    W (accept d) (frames n r) j = d := by
  classical
  let _ := choice_exists hr
  obtain ⟨T,hT,hj',he⟩ := exists_attaining_menu (accept d) (frames n r) hp
  have hlt : T.card < (univ : Finset (Choice n r)).card := by
    rw [card_univ,choice_card]
    exact lt_of_le_of_lt hj' hj
  obtain ⟨I,_,hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact he.symm.trans (menu_misses d hd T hT I hi)

def required (n : ℕ) : ℝ := (Real.sqrt n)⁻¹

theorem required_pos (hn : 0 < n) : 0 < required n :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))

theorem threshold_iff (hn : 0 < n) (A : Frame n r) (I : Choice n r) :
    A ∈ accept (required n) I ↔ Valid A I := by
  rw [Valid,inverse_iff _ (Nat.cast_nonneg _)]
  unfold accept
  change (∀ x, (required n)^2 * sq x ≤ sq (block A I *ᵥ x)) ↔ _
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [required,inv_pow,Real.sq_sqrt hp.le,inv_mul_le_iff₀ hp]

theorem zero_iff (hr : r ≤ n) (hn : 0 < n) :
    W (accept (required n)) (frames n r) (n.choose r) = 0 ↔ Claim n r := by
  classical
  let _ := choice_exists hr
  have hj : 1 ≤ n.choose r := Nat.choose_pos hr
  have hc := compact_frames n r
  have hk := frames_nonempty hr
  have hs := accept_nonempty (n := n) (r := r) _ (required_pos hn).le
  have hnn := (W_inf_nonneg _ hc hk).trans (W_inf_le_W _ hc hk hs hj)
  have eq : ∀ I : Choice n r, ∀ A, strategyErr (accept (required n)) I A ≤ 0 ↔
      Valid A I := by
    intro I A
    rw [strategyErr_eq_infDist_S, ← threshold_iff hn,
      (accept_closed (required n) I).mem_iff_infDist_zero (hs I)]
    exact ⟨fun h => le_antisymm h Metric.infDist_nonneg,fun h => h.le⟩
  have cv := W_le_iff_closed_nbhd_cover (accept (required n)) hc hk hj (0 : ℝ)
  constructor
  · intro h A ha
    obtain ⟨T,_,_,hcover⟩ := cv.mp h.le
    obtain ⟨I,_,he⟩ := Set.mem_iUnion₂.mp (hcover (show A ∈ frames n r from ha))
    exact ⟨I,(eq I A).mp he⟩
  intro h
  refine le_antisymm (cv.mpr ?_) hnn
  refine ⟨univ,univ_nonempty,by rw [card_univ,choice_card],fun A hA => ?_⟩
  obtain ⟨I,hI⟩ := h A hA
  exact Set.mem_iUnion₂.mpr ⟨I,mem_univ _,(eq I A).mpr hI⟩

/-- Exact reduction to the last value of the menu error sequence. -/
theorem last_value :
    Original ↔ ∀ n r : ℕ, 1 ≤ r → r < n →
      W (accept (required n)) (frames n r) (n.choose r) = 0 := by
  constructor
  · exact fun h n r hr hn => (zero_iff hn.le (lt_of_le_of_lt (Nat.zero_le _) hn)).mpr (h n r hr hn)
  · exact fun h n r hr hn => (zero_iff hn.le (lt_of_le_of_lt (Nat.zero_le _) hn)).mp (h n r hr hn)

end RA18
