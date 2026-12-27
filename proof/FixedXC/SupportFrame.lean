module

public import FixedXC.Generic
public import FixedXC.Growth
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Finite test matrices with a unique intersection of the incident supporting
hyperplanes at each column. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC

/-- Each sample has a small group of supporting tests determining it uniquely. -/
structure SupportFrame (d n : ℕ) where
  p : Fin n → Point d
  independent : AlgebraicIndependent ℚ (fun a : Fin n × Fin d ↦ p a.1 a.2)
  f : Fin n → Fin (d+1) → Point d →ₗ[ℝ] ℝ
  valid : ∀ i l j, f i l (p i) ≤ f i l (p j)
  unique : ∀ i x, (∀ l, f i l x = f i l (p i)) → x = p i

namespace SupportFrame

variable {d n : ℕ}

private theorem perturb (p : Fin n → Point d) (i : Fin n) (f : Point d →ₗ[ℝ] ℝ)
    (hs : ∀ j, i ≠ j → f (p i) < f (p j)) (k : Fin d) :
    ∃ a : ℝ, ∀ j, a * f (p i) + p i k ≤ a * f (p j) + p j k := by
  let b (j) := |p j k - p i k| / (f (p j) - f (p i))
  have hb (j) : 0 ≤ b j := by
    by_cases h : i = j
    · simp [b, h]
    · exact div_nonneg (abs_nonneg _) (sub_nonneg.mpr (hs j h).le)
  refine ⟨∑ j, b j, fun j ↦ ?_⟩
  by_cases h : i = j
  · rw [h]
  have ha : b j ≤ ∑ l, b l := Finset.single_le_sum (fun l _ ↦ hb l) (Finset.mem_univ j)
  have hm := (div_le_iff₀ (sub_pos.mpr (hs j h))).mp ha
  linarith only [(abs_le.mp hm).1]

theorem exists_of_size (hd : 2 ≤ d) (hn : d+1 ≤ n) : Nonempty (SupportFrame d n) := by
  obtain ⟨p, _, _, _, hi, ht⟩ := Lower.generic_vertices hd hn
  choose f hf using ht
  choose a ha using fun i k ↦ perturb p i (f i) (hf i) k
  let g (i : Fin n) (k : Fin d) : Point d →ₗ[ℝ] ℝ :=
    a i k • f i + EuclideanSpace.projₗ k
  refine ⟨⟨p, hi, fun i ↦ Fin.cons (f i) (g i), ?_, ?_⟩⟩
  · intro i l j
    cases l using Fin.cases with
    | zero =>
      by_cases hij : i = j
      · rw [hij]
      · exact (hf i j hij).le
    | succ k =>
      rw [Fin.cons_succ]
      exact ha i k j
  · intro i x hx
    have h₀ : f i x = f i (p i) := hx 0
    ext k
    have h₁ := hx k.succ
    rw [Fin.cons_succ] at h₁
    change a i k * f i x + x k = a i k * f i (p i) + p i k at h₁
    rw [h₀] at h₁
    exact add_left_cancel h₁

variable (q : SupportFrame d n)

def slack (u : Fin n × Fin (d+1)) (j : Fin n) := q.f u.1 u.2 (q.p j) - q.f u.1 u.2 (q.p u.1)

theorem slack_nn (u : Fin n × Fin (d+1)) (j : Fin n) : 0 ≤ q.slack u j :=
  sub_nonneg.mpr (q.valid ..)

def scale : ℝ := (∑ a : (Fin n × Fin (d+1)) × Fin n, q.slack a.1 a.2) + 1

theorem scale_pos : 0 < q.scale :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun _ _ ↦ q.slack_nn _ _)) zero_lt_one

def matrix : Matrix (Fin (n * (d+1))) (Fin n) ℝ :=
  Matrix.of (fun i j ↦ q.slack (finProdFinEquiv.symm i) j / q.scale)

theorem matrix_at (u : Fin n × Fin (d+1)) (j : Fin n) :
    q.matrix (finProdFinEquiv u) j = q.slack u j / q.scale := by
  simp only [matrix, Matrix.of_apply, Equiv.symm_apply_apply]

theorem bounds (i : Fin (n * (d+1))) (j : Fin n) : 0 ≤ q.matrix i j ∧ q.matrix i j ≤ 1 := by
  change 0 ≤ q.slack _ j / q.scale ∧ q.slack (finProdFinEquiv.symm i) j / q.scale ≤ 1
  refine ⟨div_nonneg (q.slack_nn _ _) q.scale_pos.le, (div_le_one q.scale_pos).mpr ?_⟩
  exact (Finset.single_le_sum
    (f := fun a : (Fin n × Fin (d+1)) × Fin n ↦ q.slack a.1 a.2)
    (fun _ _ ↦ q.slack_nn _ _) (Finset.mem_univ (finProdFinEquiv.symm i, j))).trans
      (le_add_of_nonneg_right zero_le_one)

theorem rank_le : q.matrix.rank ≤ d+1 := by
  obtain ⟨P, hP⟩ := test_coordinates q.p
  let t (u : Fin n × Fin (d+1)) : Test q.p :=
    ⟨(q.f u.1 u.2, -q.f u.1 u.2 (q.p u.1)), fun j ↦ by
      rw [← sub_eq_add_neg]
      exact q.slack_nn u j⟩
  choose c hc using fun u ↦ hP (t u)
  let X : Matrix (Fin (n * (d+1))) (Fin (d+1)) ℝ :=
    Matrix.of fun i k ↦ c (finProdFinEquiv.symm i) k / q.scale
  let Y : Matrix (Fin (d+1)) (Fin n) ℝ := Matrix.of fun k j ↦ P j k
  have he : q.matrix = X * Y := by
    ext i j
    let u := finProdFinEquiv.symm i
    have hh : q.slack u j = ∑ k, P j k * c u k := by
      simpa only [testColumn, t, sub_eq_add_neg, slack] using hc u j
    change q.slack u j / q.scale = ∑ k, c u k / q.scale * P j k
    rw [hh, Finset.sum_div]
    exact Finset.sum_congr rfl (fun k _ ↦ by ring)
  rw [he]
  exact (Matrix.rank_mul_le_left X Y).trans X.rank_le_width

end SupportFrame
end FixedXC
