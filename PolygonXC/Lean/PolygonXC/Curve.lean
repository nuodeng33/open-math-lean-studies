module

public import PolygonXC.Strip
import Mathlib.Order.Interval.Finset.Nat

/-! Partition by the number of sample points crossed, independently of their spacing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC.Dictionary
open StructureCompetition Set

variable {n k r j : ℕ} [NeZero n] {C : ℝ} {t : Fin n → ℝ}

def mark (t : Fin n → ℝ) (i : ℕ) := t ⟨min i (n-1), by have := NeZero.pos n; omega⟩

def curve (t : Fin n → ℝ) :=
  sweep t '' Set.Icc (mark t 0) (mark t n)

def curveErr (t : Fin n → ℝ) (r j : ℕ) :=
  W (strategy (n := n) (r := r)) (curve t) j

theorem mark_mono (ht : StrictMono t) : Monotone (mark t) :=
  fun _ _ hab => ht.monotone (Fin.val_fin_le.mp (min_le_min hab le_rfl))

theorem has_sample (ht : StrictMono t) (i : Fin n) : columns (tangent t) i ∈ curve t := by
  have h : t i = mark t i.val := by
    unfold mark
    congr 1
    exact Fin.ext (by dsimp; omega)
  refine ⟨t i,?_,rfl⟩
  rw [h]
  exact ⟨mark_mono ht (Nat.zero_le _), mark_mono ht i.isLt.le⟩

theorem curve_ne (ht : StrictMono t) : (curve t).Nonempty :=
  ⟨_,has_sample ht 0⟩

theorem compact_curve (t : Fin n → ℝ) : IsCompact (curve t) := by
  apply isCompact_Icc.image
  apply continuous_pi
  intro i
  unfold sweep
  exact Continuous.div (by fun_prop) (by unfold mass; fun_prop)
    (fun u => (mul_pos (mass_pos _) (mass_pos _)).ne')

private theorem window_size (ht : StrictMono t) (i k : ℕ) :
    (interior t (mark t i) (mark t (i+k))).card ≤ k := by
  have h : Set.MapsTo Fin.val (↑(interior t (mark t i) (mark t (i+k))) : Set (Fin n))
      (↑(Finset.Ioo i (i+k)) : Set ℕ) := by
    intro l hl
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hl
    have h₁ : min i (n-1) < l.val := ht.lt_iff_lt.mp ha
    have h₂ : l.val < min (i+k) (n-1) := ht.lt_iff_lt.mp hb
    exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  exact (Finset.card_le_card_of_injOn _ h Fin.val_injective.injOn).trans (by rw [Nat.card_Ioo]; omega)

private theorem intervals {f : ℕ → ℝ} (k : ℕ) {u : ℝ}
    (hj : 1 ≤ j) (ha : f 0 ≤ u) (hb : u ≤ f (j*k)) :
    ∃ g : Fin j, u ∈ Set.Icc (f (g.val*k)) (f (g.val*k+k)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [Nat.succ_mul] at hb
    rcases le_total (f (j*k)) u with hju|huj
    · exact ⟨⟨j,by omega⟩,hju,hb⟩
    · by_cases hz : j = 0
      · subst j
        exact ⟨0,by simpa using ha,by simpa using hb⟩
      obtain ⟨g,hg⟩ := ih (by omega) huj
      exact ⟨g.castSucc,hg⟩

theorem exact_curve (ht : StrictMono t) (hC : 0 < C) (hc : ChainBound C)
    (hj : 1 ≤ j) (hk : n ≤ j*k) (hr : C * Real.sqrt k + 6 ≤ r) :
    curveErr t r j = 0 := by
  classical
  let _ : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  let _ : Nonempty (Dict n r) := ⟨fun _ _ => ⟨0,by constructor <;> norm_num⟩⟩
  have ex (g : Fin j) := sweep_dictionary ht hC hc (window_size ht (g.val*k) k) hr
  choose D hD using ex
  let T := Finset.univ.image D
  have ht' : T.Nonempty := Finset.univ_nonempty.image _
  have hCard : T.card ≤ j := Finset.card_image_le.trans (by simp)
  have hK := compact_curve t
  have hne := curve_ne ht
  let S := strategy (n := n) (r := r)
  apply le_antisymm _ ((W_inf_nonneg S hK hne).trans (W_inf_le_W S hK hne strategy_ne hj))
  refine (W_le_menuErr S hK hne _ ht' hCard).trans ((menuErr_le_iff S hne T ht' 0 hK).mpr ?_)
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨g,hg⟩ := intervals (f := mark t) k hj hu.1 (hu.2.trans (mark_mono ht hk))
  have hm : D g ∈ T := Finset.mem_image_of_mem D (Finset.mem_univ _)
  apply (Finset.inf'_le (f := fun d => strategyErr S d (sweep t u)) hm).trans
  rw [strategyErr_eq_infDist_S]
  exact (Metric.infDist_zero_of_mem (hD g _ hg)).le

end PolygonXC.Dictionary
