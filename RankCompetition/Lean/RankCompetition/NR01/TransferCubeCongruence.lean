module

public import RankCompetition.NR01.TransferCubePolygon
public import RankCompetition.NR01.TransferExactDistance

/-! A signed middle matrix is allowed provided the two outside
factors are nonnegative and multiplication by the middle matrix
preserves the rank of the first factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer
open SpanCuts

variable {n r : ℕ} {B : Matrix (Fin n) (Fin r) ℝ} {M : Matrix (Fin r) (Fin r) ℝ}
  {D : Matrix (Fin n) (Fin n) ℝ}

def SignedFactors (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :=
  ∃ (B : Matrix (Fin n) (Fin r) ℝ) (M : Matrix (Fin r) (Fin r) ℝ),
    (∀ i k, 0 ≤ B i k) ∧ (∀ i k, 0 ≤ (B*M) i k) ∧ (B*M).rank = B.rank ∧
    D = B * M * Bᵀ

lemma signed_hollow (hb : ∀ i k, 0 ≤ B i k) (hm : ∀ i k, 0 ≤ (B*M) i k)
    (he : D = B * M * Bᵀ) (hz : ∀ i, D i i = 0)
    (hp : ∀ i j, i ≠ j → 0 < D i j) :
    Hollow (B*M).row B.row := by
  refine ⟨hm,hb,?_,?_⟩
  · intro i k
    have h := hz i
    rw [he,Matrix.mul_apply] at h
    exact mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s := univ)
      (fun l _ => mul_nonneg (hm i l) (hb i l))).mp h k (mem_univ _))
  intro i j hne
  have h := hp i j hne
  rw [he,Matrix.mul_apply] at h
  by_contra! hh
  exact h.ne' (sum_eq_zero fun k _ => mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hh k)))

lemma row_dim (B : Matrix (Fin n) (Fin r) ℝ) : dim B.row univ = B.rank := by
  have he : B.row '' (↑(univ : Finset (Fin n)) : Set (Fin n)) = Set.range B.row :=
    by ext; simp
  rw [dim,SpanCuts.hull,he,← Matrix.rank_transpose,← Matrix.finrank_span_range_col]
  rfl

lemma signed_joint (h : SignedFactors D r) (hz : ∀ i, D i i = 0)
    (hp : ∀ i j, i ≠ j → 0 < D i j) (hr : D.rank ≤ 3) :
    ∃ F G : Fin n → Fin r → ℝ, Hollow F G ∧ 2 * together F G ≤ r+3 := by
  obtain ⟨B,M,hb,hm,hd,he⟩ := h
  refine ⟨_,_,signed_hollow hb hm he hz hp,?_⟩
  have h₁ : together (B*M).row B.row ≤ dim B.row univ :=
    together_le B.row Mᵀ.mulVecLin LinearMap.id
      (fun i => by ext k; simp [Matrix.row,Matrix.mul_apply];rfl)
      (fun _ => rfl)
  rw [row_dim] at h₁
  have h₂ := Matrix.rank_mul_ge (B*M) Bᵀ
  rw [hd,Matrix.rank_transpose,← he,Fintype.card_fin] at h₂
  omega

theorem SignedFactors.lower (hn : 3 ≤ n) (h : SignedFactors D r)
    (hz : ∀ i, D i i = 0) (hp : ∀ i j, i ≠ j → 0 < D i j)
    (hr : D.rank ≤ 3) : prediction n ≤ r := by
  obtain ⟨F,G,hg,hd⟩ := signed_joint h hz hp hr
  exact hg.lower hn hd

theorem lower_signed_distance (hn : 3 ≤ n) (h : SignedFactors (distance n) r) :
    prediction n ≤ r := h.lower hn distance_diag distance_positive (distance_rank n)

end RankCompetition.NR01.Transfer
