module

public import PolygonXC.Adaptive
public import PolygonXC.Planar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Exact width three on a parameter interval between consecutive samples.
The mixed Bernstein coefficient is nonnegative because the open interval
contains no sample. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC.Dictionary
open StructureCompetition Set

variable {n r : ℕ} [NeZero n] {t : Fin n → ℝ}

private def basisRow (a b x : ℝ) : Fin 3 → ℝ :=
  ![(x - a)^2, (x - a) * (x - b), (x - b)^2]

private def blending (a b u : ℝ) : Fin 3 → ℝ :=
  ![(b - u)^2, 2 * (b - u) * (u - a), (u - a)^2]

private lemma polarize (a b x u : ℝ) :
    (x-u)^2 * (b-a)^2 = ∑ l, basisRow a b x l * blending a b u l := by
  simp [basisRow, blending, Fin.sum_univ_three]
  ring

theorem adjacent_dictionary (a b : ℝ) (hab : a < b)
    (he : ∀ i, t i ≤ a ∨ b ≤ t i) (hr : 3 ≤ r) :
    ∃ D : Dict n r, ∀ u ∈ Icc a b, sweep t u ∈ strategy D := by
  let M := fun (i : Fin n) (u : Icc a b) ↦ sweep t u.val i
  have hw : Width M 3 := by
    refine ⟨fun i l ↦ basisRow a b (t i) l / mass (t i), ?_, ?_⟩
    · intro i l
      apply div_nonneg _ (mass_pos _).le
      fin_cases l
      · exact sq_nonneg _
      · rcases he i with hi|hi
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi)
            (sub_nonpos.mpr (hi.trans hab.le))
        · exact mul_nonneg (sub_nonneg.mpr (hab.le.trans hi)) (sub_nonneg.mpr hi)
      · exact sq_nonneg _
    · intro u
      refine ⟨fun l ↦ blending a b u.val l / ((b-a)^2 * mass u.val), ?_, ?_⟩
      · intro l
        apply div_nonneg _ (mul_nonneg (sq_nonneg _) (mass_pos _).le)
        fin_cases l
        · exact sq_nonneg _
        · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr u.property.2))
            (sub_nonneg.mpr u.property.1)
        · exact sq_nonneg _
      · intro i
        simp only [M, sweep, div_mul_div_comm]
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← polarize]
        have ha := mass_pos (t i)
        have hu := mass_pos u.val
        have hd := sub_pos.mpr hab
        field_simp
  obtain ⟨D,y,hy⟩ := normalized (A := M)
    (fun i u ↦ (sweep_bounds t u.val i).2.trans (by norm_num)) (hw.pad hr)
  exact ⟨D, fun u hu ↦ ⟨y ⟨u,hu⟩, hy _⟩⟩

private lemma hits (f : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) {u : ℝ}
    (ha : f 0 ≤ u) (hb : u ≤ f k) :
    ∃ g : Fin k, u ∈ Icc (f g.val) (f (g.val+1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases le_total (f k) u with h|h
    · exact ⟨⟨k,by omega⟩,h,hb⟩
    · by_cases h₀ : k = 0
      · subst k
        exact ⟨0,ha,hb⟩
      obtain ⟨g,hg⟩ := ih (by omega) h
      exact ⟨g.castSucc,hg⟩

/-- One dictionary per gap between consecutive sample parameters suffices. -/
theorem width_three_exact (hn : 2 ≤ n) (ht : StrictMono t)
    (hr : 3 ≤ r) {j : ℕ} (hj : n-1 ≤ j) : curveErr t r j = 0 := by
  classical
  have hj' : 1 ≤ j := by omega
  let _ : Nonempty (Fin (n-1)) := ⟨⟨0, by omega⟩⟩
  have ex (g : Fin (n-1)) :
      ∃ D : Dict n r, ∀ u ∈ Icc (mark t g.val) (mark t (g.val+1)), sweep t u ∈ strategy D := by
    have hg := g.isLt
    apply adjacent_dictionary _ _ _ _ hr
    · apply ht
      simp only [Fin.mk_lt_mk]
      omega
    · intro i
      rcases le_or_gt i.val g.val with hi|hi
      · exact .inl (ht.monotone (Fin.val_fin_le.mp (by dsimp; omega)))
      · exact .inr (ht.monotone (Fin.val_fin_le.mp (by dsimp; omega)))
  choose D hD using ex
  let T := Finset.univ.image D
  have ht' : T.Nonempty := Finset.univ_nonempty.image _
  have hCard : T.card ≤ j := Finset.card_image_le.trans (by simpa using hj)
  have hK := compact_curve t
  have hne := curve_ne ht
  let S := strategy (n := n) (r := r)
  apply le_antisymm _ ((W_inf_nonneg S hK hne).trans (W_inf_le_W S hK hne strategy_ne hj'))
  refine (W_le_menuErr S hK hne _ ht' hCard).trans ((menuErr_le_iff S hne T ht' 0 hK).mpr ?_)
  rintro _ ⟨u,hu,rfl⟩
  have hm' : mark t n = mark t (n-1) := by simp [mark]
  obtain ⟨g,hg⟩ := hits (mark t) (n-1) (by omega) hu.1 (hu.2.trans hm'.le)
  have hm : D g ∈ T := Finset.mem_image_of_mem D (Finset.mem_univ _)
  apply (Finset.inf'_le (f := fun d => strategyErr S d (sweep t u)) hm).trans
  rw [strategyErr_eq_infDist_S]
  exact (Metric.infDist_zero_of_mem (hD g _ hg)).le

end PolygonXC.Dictionary
