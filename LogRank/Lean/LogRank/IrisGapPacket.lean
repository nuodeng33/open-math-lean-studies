module

public import LogRank.IrisGap

/-! Aggregate positive covariance comparisons for the original and marked readings. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I : Type} [Fintype I] {d n : ℕ}
    {A B S : Matrix I I ℝ} {c b ε : ℝ}

open Mica

theorem response_mono (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : (B-A).PosSemidef) (p : Packet I) (d : ℕ) (x : I → ℝ) :
    response d p A x ≤ response d p B x :=
  sum_le_sum fun _ _ => div_le_div_of_nonneg_right (energy_mono ha hb h _) (by positivity)

private theorem upper_gap (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : S.PosSemidef) (hc : 0 ≤ c) (hab : (B-A).PosSemidef)
    (hbs : (S-B).PosSemidef) (hgap : (c • S - (B-A)).PosSemidef)
    (hn : n ≤ d) (x : Tape I n → ℝ) :
    energy B x / (n.factorial:ℝ) - energy A x / (n.factorial:ℝ) ≤
      (d*c) * (energy S x / (n.factorial:ℝ)) := by
  rw [← sub_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((energy_gap ha hb hs hc hab hbs hgap x).trans ?_)
    (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hc) (energy_nn hs _)

theorem score_gap (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : S.PosSemidef) (hc : 0 ≤ c) (hab : (B-A).PosSemidef)
    (hbs : (S-B).PosSemidef) (hgap : (c • S - (B-A)).PosSemidef)
    (p : Packet I) (d : ℕ) (ε : ℝ) :
    Mica.score d ε p B - Mica.score d ε p A ≤ (d*c) * Mica.score d 0 p S := by
  rw [Mica.score,Mica.score,Mica.score,add_sub_add_left_eq_sub,zero_add,← sum_sub_distrib,Finset.mul_sum]
  exact sum_le_sum fun _ hi => upper_gap ha hb hs hc hab hbs hgap (mem_range.mp hi) _

theorem response_gap (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : S.PosSemidef) (hc : 0 ≤ c) (hab : (B-A).PosSemidef)
    (hbs : (S-B).PosSemidef) (hgap : (c • S - (B-A)).PosSemidef)
    (p : Packet I) (d : ℕ) (x : I → ℝ) :
    response d p B x - response d p A x ≤ (d*c) * response d p S x := by
  rw [response,response,response,← sum_sub_distrib,Finset.mul_sum]
  exact sum_le_sum fun _ hi => upper_gap ha hb hs hc hab hbs hgap (mem_range.mp hi).le _

private theorem upper_scale (ha : A.PosSemidef) (hc : 1 ≤ c)
    (hn : n ≤ d) (x : Tape I n → ℝ) :
    energy (c • A) x / (n.factorial:ℝ) ≤ c^d * (energy A x / (n.factorial:ℝ)) := by
  rw [energy_scale,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hn)
    (div_nonneg (energy_nn ha _) (by positivity))

theorem score_scale (ha : A.PosSemidef) (hc : 1 ≤ c) (p : Packet I) (d : ℕ) :
    Mica.score d 0 p (c • A) ≤ c^d * Mica.score d 0 p A := by
  rw [Mica.score,Mica.score,zero_add,zero_add,Finset.mul_sum]
  exact sum_le_sum fun _ hi => upper_scale ha hc (mem_range.mp hi) _

theorem response_scale (ha : A.PosSemidef) (hc : 1 ≤ c)
    (p : Packet I) (d : ℕ) (x : I → ℝ) :
    response d p (c • A) x ≤ c^d * response d p A x := by
  rw [response,response,Finset.mul_sum]
  exact sum_le_sum fun _ hi => upper_scale ha hc (mem_range.mp hi).le _

end LogRank.Iris
