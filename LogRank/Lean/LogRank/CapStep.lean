module

public import LogRank.ScoreSpan
public import LogRank.RidgeGram
public import Mathlib.Data.Fintype.Option

/-! Cover a point cloud by smaller Euclidean balls using only the
rank of one entrywise power of its Gram matrix. The centers are
chosen independently of the queried point. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Caps

open Matrix Finset
variable {X I : Type} [Fintype I] {K d : ℕ} {R : ℝ}

def normSq (u : I → ℝ) : ℝ := u ⬝ᵥ u

def moment (v : X → I → ℝ) (d : ℕ) : Matrix X X ℝ :=
  Matrix.of fun x y => (v x ⬝ᵥ v y)^d

def step (K : ℕ) : ℝ := 1/(2*(K:ℝ))

def ratio (K : ℕ) : ℝ := 1-step K ^ 2

theorem step_pos (hK : 0 < K) : 0 < step K := by unfold step; positivity

theorem ratio_half (hK : 0 < K) : 1/2 ≤ ratio K := by
  have hh : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hl : step K ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold ratio
  nlinarith [step_pos hK]

theorem ratio_nonneg (hK : 0 < K) : 0 ≤ ratio K :=
  (by norm_num : (0:ℝ) ≤ 1/2).trans (ratio_half hK)

theorem shifted (u v : I → ℝ) (hK : 0 < K)
    (hu : normSq u ≤ R) (hv : normSq v ≤ R) (he : step K*R ≤ v ⬝ᵥ u) :
    normSq (u - step K • v) ≤ ratio K * R := by
  have hx := mul_le_mul_of_nonneg_left he (step_pos hK).le
  have hy := mul_le_mul_of_nonneg_left hv (sq_nonneg (step K))
  unfold normSq at hu hy ⊢
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_smul,
    smul_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm u v]
  unfold ratio
  simp only [smul_eq_mul]
  linarith

theorem signed_shift (u v : I → ℝ) (hK : 0 < K)
    (hu : normSq u ≤ R) (hv : normSq v ≤ R) (he : step K*R ≤ |v ⬝ᵥ u|) :
    ∃ b : Bool, normSq (u - step K • (if b then v else -v)) ≤ ratio K * R := by
  rcases le_abs.mp he with hh | hh
  · exact ⟨true,shifted u v hK hu hv hh⟩
  exact ⟨false,shifted u (-v) hK hu (by simpa [normSq] using hv) (by simpa using hh)⟩



theorem detected (v : X → I → ℝ) (hR : 0 ≤ R) (hK : 0 < K) (hd : 0 < d)
    (hm : (moment v d).rank ≤ K^d)
    (s : Fin (moment v d).rank → X)
    (hs : ∀ x y, |moment v d x y| ≤ ∑ i, |moment v d (s i) y|)
    (x : X) (hx : R/2 < normSq (v x)) :
    ∃ i, step K * R ≤ |v (s i) ⬝ᵥ v x| := by
  by_contra! h
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  apply (pow_lt_pow_left₀ hx (by positivity) hd.ne').not_ge
  calc
    _ = |moment v d x x| := (abs_of_nonneg (pow_nonneg (Ridge.self_nonneg _) d)).symm
    _ ≤ ∑ i, |moment v d (s i) x| := hs x x
    _ ≤ ∑ _i : Fin (moment v d).rank, (step K*R)^d := by
      refine sum_le_sum fun i _ => ?_
      rw [moment,Matrix.of_apply,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i).le _
    _ ≤ (K:ℝ)^d*(step K*R)^d := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm)
        (pow_nonneg (mul_nonneg (step_pos hK).le hR) _)
    _ = _ := by
      rw [← mul_pow]
      congr 1
      unfold step
      field_simp

/-- One step of a Euclidean cover using a largest minor.
The sign and one index describe the new center. -/
theorem cover_step [Fintype X] (v : X → I → ℝ) (hR : 0 ≤ R) (hK : 0 < K) (hd : 0 < d)
    (hm : (moment v d).rank ≤ K^d) (hv : ∀ x, normSq (v x) ≤ R) :
    ∃ c : Option (Fin (moment v d).rank × Bool) → I → ℝ,
      ∀ x, ∃ i, normSq (v x-c i) ≤ ratio K * R := by
  obtain ⟨s,hs⟩ := Scores.spanner (moment v d)
  let c : Option (Fin (moment v d).rank × Bool) → I → ℝ
    | none => 0
    | some (i,b) => step K • (if b then v (s i) else -v (s i))
  refine ⟨c,fun x => ?_⟩
  by_cases hx : normSq (v x) ≤ R/2
  · refine ⟨none,?_⟩
    simp only [c,sub_zero]
    exact hx.trans (by linarith [mul_le_mul_of_nonneg_right (ratio_half hK) hR])
  obtain ⟨i,hi⟩ := detected v hR hK hd hm s hs x (lt_of_not_ge hx)
  obtain ⟨b,hb⟩ := signed_shift _ _ hK (hv x) (hv (s i)) hi
  exact ⟨some (i,b),hb⟩

end LogRank.Caps
