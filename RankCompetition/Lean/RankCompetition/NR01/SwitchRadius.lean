module

public import RankCompetition.NR01.TwoDictionaries
public import StructureCompetition.Perturbation

/-!
A robust two-dictionary advantage. The competing single dictionary
and its coefficients can be arbitrarily large. The two dictionaries
used on the other side are bounded and have one fewer column each.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition Set Real
namespace RankCompetition.NR01

variable {n j r : ℕ}

theorem moving_columns [NeZero n] (A B : Fin n → Fin n → ℝ) (r j : ℕ)
    (hj : 1 ≤ j) {δ : ℝ} (hδ : dist (columns A) (columns B) ≤ δ) :
    |menuValue A r j - menuValue B r j| ≤ δ := by
  let S := strategy (n:=n) (r:=r)
  have h : 0 ≤ δ := dist_nonneg.trans hδ
  have he := (dist_pi_le_iff h).mp hδ
  have ht := W_perturbation_bound S S (K₁:=range (columns A)) (K₂:=range (columns B))
    (finite_range _).isCompact (range_nonempty _) (finite_range _).isCompact (range_nonempty _)
    (η:=0) (δ:=δ)
    (by rintro _ ⟨i,rfl⟩; exact ⟨_,mem_range_self i,he i⟩)
    (by rintro _ ⟨i,rfl⟩; exact ⟨_,mem_range_self i,by rw [dist_comm];exact he i⟩)
    (by exact fun i => ⟨i,fun _ _ => le_of_eq (add_zero _).symm⟩)
    (by exact fun i => ⟨i,fun _ _ => le_of_eq (add_zero _).symm⟩)
    j hj
  rwa [zero_add] at ht

def buffer (n : ℕ) : ℝ :=
  min (1-cos (theta n)) (menuValue (slack n) (prediction n-1) 1)

theorem buffer_positive (hn : 3 ≤ n) :
    0 < buffer n ↔ Exact n (prediction n) := by
  have ht : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h₁ : theta n < π := by
    have hx : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact div_lt_self pi_pos hx
  have h₂ : 0 < theta n := div_pos pi_pos ht
  have h₃ : cos (theta n) < 1 := (cos_lt_cos_of_nonneg_of_le_pi le_rfl h₁.le h₂).trans_eq cos_zero
  rw [buffer,lt_min_iff,and_iff_right (sub_pos.mpr h₃),← exact_iff_gap hn]

theorem unrestricted_error (hn : 3 ≤ n) {Y : Fin n → Fin n → ℝ}
    (hf : Factors Y (prediction n-1)) :
    buffer n ≤ dist (columns (slack n)) (columns Y) := by
  let : NeZero n := ⟨by omega⟩
  by_contra! h
  have hl := lt_min_iff.mp h
  have hy (i j) : Y i j ≤ 2 := by
    have hh := (dist_pi_le_iff dist_nonneg).mp
      (le_refl (dist (columns (slack n)) (columns Y))) j
    have he := (dist_pi_le_iff dist_nonneg).mp (le_refl (dist
      (columns (slack n) j) (columns Y j))) i
    change dist (slack n i j) (Y i j) ≤ _ at he
    have hb := he.trans (hh.trans hl.1.le)
    rw [Real.dist_eq,abs_le] at hb
    unfold slack entry at hb
    linarith only [hb.1,neg_one_le_cos (((↑(2*i.val+1 : ℕ):ℝ) - ↑(2*j.val:ℕ)) * theta n)]
  have hh := moving_columns (slack n) Y (prediction n-1) 1 le_rfl le_rfl
  rw [(threshold Y hy).mpr hf,sub_zero] at hh
  exact hl.2.not_ge ((le_abs_self _).trans hh)

theorem robust_switch (hn : 4 ≤ n) (he : Exact n (prediction n)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Fin n → Fin n → ℝ,
      dist (columns (slack n)) (columns A) ≤ ε →
      menuValue A (prediction n-2) 2 ≤ ε ∧
        ∀ Y, Factors Y (prediction n-1) → 2*ε ≤ dist (columns A) (columns Y) := by
  let : NeZero n := ⟨by omega⟩
  have h : 0 < buffer n := (buffer_positive (by omega)).mpr he
  refine ⟨buffer n / 3,by positivity,?_⟩
  intro A hA
  constructor
  · have hh := moving_columns (slack n) A (prediction n-2) 2 (by decide) hA
    rw [cover_two_less hn le_rfl,zero_sub,abs_neg] at hh
    exact (le_abs_self _).trans hh
  intro Y hY
  have ht := (unrestricted_error (by omega) hY).trans
    (dist_triangle (columns (slack n)) (columns A) (columns Y))
  linarith

end RankCompetition.NR01
