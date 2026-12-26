module

public import TR03.Volume
public import StructureCompetition.FiniteCover
import Mathlib.Tactic.Linarith

/-! The full minimax value as an attained covering threshold.
The target is the complete residual vector of a single orientation.
The sup metric preserves each selection's loss exactly.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset StructureCompetition
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k j : ℕ} {l : ι → ℝ}

def errors (k : ℕ) (l : ι → ℝ) (V : Ortho ι) (I : Pick ι k) := err (gram l V) I.val

def targets (k : ℕ) (l : ι → ℝ) := Set.range (errors k l)

def face (I : Pick ι k) : Set (Pick ι k → ℝ) := {p | p I = 0}

def menu (k j : ℕ) (l : ι → ℝ) : ℝ := W face (targets k l) j

theorem compact_errors (hl : Positive l) (k : ℕ) : IsCompact (targets k l) :=
  isCompact_range (continuous_pi fun I => continuous_errors hl I.val)

theorem error_cost (hl : Positive l) (V : Ortho ι) (I : Pick ι k) :
    strategyErr face I (errors k l V) = err (gram l V) I.val := by
  classical
  let u := errors k l V
  have hv : 0 ≤ u I := error_nonneg (gram_pos hl V) I.val
  have h0 : Function.update u I 0 ∈ face I := Function.update_self ..
  rw [strategyErr_eq_infDist_S]
  refine le_antisymm ((Metric.infDist_le_dist_of_mem h0).trans ?_)
    ((Metric.le_infDist ⟨_,h0⟩).mpr ?_)
  · refine (dist_pi_le_iff hv).mpr fun J => ?_
    by_cases h : J = I
    · subst J
      change dist (u I) (Function.update u I 0 I) ≤ u I
      rw [Function.update_self,Real.dist_eq,sub_zero,abs_of_nonneg hv]
    change dist (u J) (Function.update u I 0 J) ≤ u I
    rw [Function.update_of_ne h,dist_self]
    exact hv
  intro v h
  change v I = 0 at h
  refine le_trans ?_ (dist_le_pi_dist u v I)
  rw [Real.dist_eq,h,sub_zero,abs_of_nonneg hv]
  exact le_rfl

theorem menu_iff (hl : Positive l) (hk : k ≤ Fintype.card ι) (hj : 1 ≤ j) (c : ℝ) :
    menu k j l ≤ c ↔
      ∃ T : Finset (Pick ι k), T.Nonempty ∧ T.card ≤ j ∧
        ∀ V : Ortho ι, ∃ I ∈ T, err (gram l V) I.val ≤ c := by
  let _ := pick_exists hk
  rw [menu,W_le_iff_closed_nbhd_cover _ (compact_errors hl k) (Set.range_nonempty _) hj]
  constructor
  · rintro ⟨T,hT,hcard,hc⟩
    refine ⟨T,hT,hcard,fun V => ?_⟩
    obtain ⟨I,hI,he⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_range_self V))
    exact ⟨I,hI, (error_cost hl V I).ge.trans he⟩
  rintro ⟨T,hT,hcard,hc⟩
  refine ⟨T,hT,hcard,?_⟩
  rintro _ ⟨V,rfl⟩
  obtain ⟨I,hI,he⟩ := hc V
  exact Set.mem_iUnion₂.mpr ⟨I,hI,(error_cost hl V I).le.trans he⟩

theorem x_le_menu (hl : Positive l) (hk : k ≤ Fintype.card ι) (hj : 1 ≤ j) :
    x k l ≤ menu k j l := by
  obtain ⟨_,_,_,h⟩ := (menu_iff hl hk hj _).mp le_rfl
  refine (x_le_iff hl hk _).mpr fun V => ?_
  obtain ⟨I,_,hI⟩ := h V
  exact ⟨I,hI⟩

theorem menu_all (hl : Positive l) (hk : k ≤ Fintype.card ι) :
    menu k ((Fintype.card ι).choose k) l = x k l := by
  let _ := pick_exists hk
  have hj : 1 ≤ (Fintype.card ι).choose k := Nat.choose_pos hk
  refine le_antisymm ((menu_iff hl hk hj _).mpr ?_) (x_le_menu hl hk hj)
  refine ⟨univ,univ_nonempty,by rw [card_univ,pick_card],fun V => ?_⟩
  obtain ⟨I,hI⟩ := (x_le_iff hl hk _).mp le_rfl V
  exact ⟨I,mem_univ _,hI⟩

theorem full_menu_equality (hl : Positive l) (hk : k < Fintype.card ι) :
    menu k ((Fintype.card ι).choose k) l = y k l ↔
       ∃ V : Ortho ι, ∀ I : Pick ι k, err (gram l V) I.val = y k l := by
  rw [menu_all hl hk.le,equality_iff hl hk]

theorem lower_of_private (hl : Positive l) (hk : k ≤ Fintype.card ι) (hj : 1 ≤ j)
    (hc : j < (Fintype.card ι).choose k) (c : ℝ)
    (h : ∀ I : Pick ι k, ∃ V : Ortho ι, ∀ J : Pick ι k, J ≠ I → c ≤ err (gram l V) J.val) :
    c ≤ menu k j l := by
  classical
  obtain ⟨T,_,ht,hT⟩ := (menu_iff hl hk hj _).mp le_rfl
  have hlt : T.card < (univ : Finset (Pick ι k)).card := by
    rw [card_univ,pick_card]
    exact ht.trans_lt hc
  obtain ⟨I,_,hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨V,hV⟩ := h I
  obtain ⟨J,hJ,he⟩ := hT V
  exact (hV J (by rintro rfl; contradiction)).trans he

end TR03
