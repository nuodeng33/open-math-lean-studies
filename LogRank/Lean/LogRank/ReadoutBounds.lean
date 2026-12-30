module

public import LogRank.ReadoutBill

/-! Bounds on the size of a menu of continuous real readouts at arbitrary positive margin. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Readout

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StructureCompetition
variable {X Y I J K : Type} {r k d n m j : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ}

variable [Fintype X] [Fintype Y] [Nonempty X]

def gap (f : X → Y → Bool) (j : ℕ) : ℝ :=
  max 0 (log (Fintype.card (Set.range f)) - log j)

theorem gap_le (hj : 1 ≤ j) (G : Type) [Fintype G] [Nonempty G]
    (hm : Fintype.card (Set.range f) ≤ j * Fintype.card G) :
    gap f j ≤ log (Fintype.card G) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  apply max_le (log_nonneg (by exact_mod_cast Fintype.card_pos (α := G)))
  have hh := log_le_log (by positivity : (0:ℝ) < Fintype.card (Set.range f))
    (Nat.cast_le.mpr hm)
  rw [Nat.cast_mul,log_mul hj'.ne' (by positivity)] at hh
  exact sub_le_iff_le_add'.mpr hh

theorem lower (f : X → Y → Bool) (ha : 16 ≤ a) (hb : 2 ≤ b)
    (hj : 1 ≤ j) (ht : 0 ≤ t) (hu : t < 1/2) (h : cost f a b j < t) :
    factor a t * (gap f j)^2 ≤ 4*((commMatrix f).rank:ℝ)*log (b+1) ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      factor a t * gap f j ≤ (commMatrix f).rank * (factor a t*θ) +
        2*log (1/θ)*log (b+1) := by
  obtain ⟨G,_,_,σ,D,hi,hm,he⟩ := pick f (by linarith) hb hj h
  obtain ⟨h₁,h₂⟩ := bill (f ∘ σ) D hi ha ht hu he
  have hr : ((commMatrix (f ∘ σ)).rank:ℝ) ≤ (commMatrix f).rank :=
    Nat.cast_le.mpr (rank_submatrix_le (commMatrix f) σ id)
  have hh := gap_le hj G hm
  have hp := (factor_pos ha hu).le
  have hl := log_nonneg (by linarith : 1 ≤ b+1)
  constructor
  · have hd := pow_le_pow_left₀ (show 0 ≤ gap f j from le_max_left _ _) hh 2
    exact (mul_le_mul_of_nonneg_left hd hp).trans (h₁.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num)) hl))
  intro θ hθ hθ'
  exact (mul_le_mul_of_nonneg_left hh hp).trans ((h₂ θ hθ hθ').trans
    (add_le_add (mul_le_mul_of_nonneg_right hr (mul_nonneg hp hθ.le)) le_rfl))

theorem nonnegative (f : X → Y → Bool) (ha : 1 ≤ a) (hb : 2 ≤ b) (hj : 1 ≤ j) :
    0 ≤ cost f a b j := by
  let _ := pool Y ha hb
  exact (W_inf_nonneg _ (Mail.rows_compact f) (Mail.rows_nonempty f)).trans
    (W_inf_le_W _ (Mail.rows_compact f) (Mail.rows_nonempty f)
      (fun D => ⟨_,midpoint D⟩) hj)

theorem half (f : X → Y → Bool) (ha : 1 ≤ a) (hb : 2 ≤ b) (hj : 1 ≤ j) :
    cost f a b j ≤ 1/2 := by
  obtain ⟨D⟩ := pool Y ha hb
  refine (W_le_menuErr profiles (Mail.rows_compact f) (Mail.rows_nonempty f)
    {D} (singleton_nonempty _) (by simpa using hj)).trans ?_
  apply (menuErr_le_iff _ (Mail.rows_nonempty f) _ _ _ (Mail.rows_compact f)).mpr
  rintro _ ⟨i,rfl⟩
  simp only [menuPointErr,inf'_singleton,strategyErr_eq_infDist_S]
  apply (Metric.infDist_le_dist_of_mem (midpoint D)).trans
  rw [dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1/2)]
  intro y
  cases h : f i y <;> norm_num [Real.dist_eq,Matrix.row_apply,bitMatrix_apply,h]

end LogRank.Readout
