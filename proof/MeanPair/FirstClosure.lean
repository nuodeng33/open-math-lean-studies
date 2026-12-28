module

public import MeanPair.Guard

/-! MEAN-PAIR. Density of the rational construction on the entire first residue locus, with all guards removed. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

lemma first_open_point (hd : Centered 12 D) (hr : r.natDegree ≤ 10)
    (hg : Guard D r a b) (μ : ℝ) : point (firstTarget D r a b μ) D ∈ locus 12 4 := by
  apply subset_closure
  exact ⟨_,_,⟨_,first_exact hg hd hr μ⟩,(first_shape hd hr _ _ _).cap,hd.cap,rfl⟩

lemma first_open_rows (hd : Centered 12 D) (hr : r.natDegree ≤ 10)
    (ho : OpenRows D r a b) (μ : ℝ) : point (firstTarget D r a b μ) D ∈ locus 12 4 := by
  apply move_locus (p := X^7*(quart a b+C μ)) (q := X^7)
  filter_upwards [guard_near ho] with t hg
  have hd' := move_center hd (q := X^7) (by rw [natDegree_X_pow];decide) t
  have eq : move (firstTarget D r a b μ) (X^7*(quart a b+C μ)) t =
      firstTarget (move D (X^7) t) r a b μ := by
    simp only [move,firstTarget,smul_eq_C_mul]
    ring
  rw [eq]
  exact first_open_point hd' hr hg μ

lemma first_extend {i : ℕ} (a b μ : ℝ)
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), point (firstTarget D (move r (X^i) t) a b μ) D ∈ locus 12 4) :
    point (firstTarget D r a b μ) D ∈ locus 12 4 := by
  apply move_locus (p := X^i) (q := 0)
  filter_upwards [h] with t ht
  simpa only [move,firstTarget,smul_zero,add_zero,add_assoc] using ht

lemma first_pivot (hd : Centered 12 D) (hr : r.natDegree ≤ 10)
    (h₁ : r.coeff 10 ≠ 0) (h₂ : r.coeff 9 ≠ 0) (a b μ : ℝ) :
    point (firstTarget D r a b μ) D ∈ locus 12 4 := by
  apply first_extend (i := 7)
  filter_upwards [remove_one (pivot D r a b)] with t ht
  apply first_open_rows hd (move_cap hr (by rw [natDegree_X_pow];decide) t)
  have h₃ : pivot D (move r (X^7) t) a b = pivot D r a b+t := by
    norm_num [pivot,move_coeff,coeff_X_pow]
    ring
  exact ⟨by simpa [move_coeff,coeff_X_pow] using h₁,
    by simpa [move_coeff,coeff_X_pow] using h₂,h₃.trans_ne ht⟩

lemma first_perturb (hd : Centered 12 D) (hr : r.natDegree ≤ 10)
    (a b μ : ℝ) : point (firstTarget D r a b μ) D ∈ locus 12 4 := by
  apply first_extend (i := 10)
  filter_upwards [remove_one (r.coeff 10)] with t ht
  apply first_extend (i := 9)
  filter_upwards [remove_one (r.coeff 9)] with u hu
  have hh := move_cap hr (q:=X^10) (by rw [natDegree_X_pow]) t
  apply first_pivot hd (move_cap hh (by rw [natDegree_X_pow];decide) u)
  · simpa [move_coeff,coeff_X_pow] using ht
  simpa [move_coeff,coeff_X_pow] using hu

theorem first_attained (hm : Centered 16 M) (hd : Centered 12 D) (hr : resR M D = 0) :
    point M D ∈ locus 12 4 := by
  obtain ⟨A,r,ha,h₁,rfl⟩ := first_center hm hd hr
  rw [quart_expansion ha]
  exact first_perturb hd h₁ _ _ _

end
end MultiplicationBudget.MeanPair
