module

public import LogRank.NormalizedPieces

/-! A relative potential based on logarithmic ratios inside
the pieces of a nonnegative factorization. At zero average
the potential vanishes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open PolygonXC
variable {p : X → ℝ} {q : Y → ℝ} {c : ℝ}

theorem piece_charge (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |charge a b| ≤ 2*(-(a*b)*log (a*b)) := by
  rcases ha.1.eq_or_lt with h|hu
  · simp [← h,charge]
  rcases hb.1.eq_or_lt with h|hv
  · simp [← h,charge]
  have hx := Real.log_nonpos hu.le ha.2
  have hy := Real.log_nonpos hv.le hb.2
  have hp : 0 ≤ a*b := mul_nonneg hu.le hv.le
  rw [charge,Real.log_mul hu.ne' hv.ne',abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(a*b))]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))
  rw [abs_of_nonpos hx,abs_of_nonpos hy]
  exact le_of_eq (by ring)

theorem piece_tangent (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 < c) : |charge a b| ≤ 2*(c-a*b - a*b*log c) := by
  apply (piece_charge ha hb).trans
  have h := Signal.portion (mul_nonneg ha.1 hb.1) hc
  linarith

def Pieces.estimate (E : Pieces F n) (p : X → ℝ) (q : Y → ℝ) :=
  ∑ j, charge (avg p (E.L j)) (avg q (E.R j))

theorem Pieces.tangent (E : Pieces F n) (hp : Paths.Mass p) (hq : Paths.Mass q)
    (hc : 0 < c) :
    |E.estimate p q| ≤ 2*(n*c-pair F p q - pair F p q * log c) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => piece_tangent (avg_range hp (E.left i)) (avg_range hq
    (E.right i)) hc)).trans
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← sum_mul,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,E.mean]

theorem Pieces.entropy (E : Pieces F n) (hp : Paths.Mass p) (hq : Paths.Mass q) :
    |E.estimate p q| ≤ 2*pair F p q*(log n - log (pair F p q)) := by
  have hz i := mul_nonneg (avg_range hp (E.left i)).1 (avg_range hq (E.right i)).1
  have hs : 0 ≤ pair F p q := (E.mean _ _).symm ▸ sum_nonneg (s := univ) (fun i _ => hz i)
  rcases hs.eq_or_lt with h₀|he
  · have hu := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hz i)).mp
      ((E.mean p q).symm.trans h₀.symm)
    have hv : E.estimate p q = 0 := sum_eq_zero fun i hi => by
      rw [charge,hu i hi];ring
    rw [hv,← h₀]
    simp
  have hn : 0 < n := by
    by_contra! h
    rw [E.mean] at he
    obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero he.ne'
    have := i.isLt
    omega
  apply (E.tangent hp hq (div_pos he (by positivity : 0 < (n:ℝ)))).trans
  rw [Real.log_div he.ne' (by positivity),mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  apply le_of_eq
  ring

end LogRank.Saddle
