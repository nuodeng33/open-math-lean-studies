module

public import LogRank.FastInvSeries
public import LogRank.FastInvLocal
public import LogRank.FastInvCover

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k n h s : ℕ} {f : Coef Z d}

variable (r : ℝ) (H : Op Z d) (z : Option (Key Z d) → ℂ)

def singleSeries (n : ℕ) : PairF Z d :=
  ∑ j ∈ range (n+1), token r (z none) n j •
    ((soloOp H (light z) ^ j) baseF)

theorem singleSeries_apply (n : ℕ) (u v : Coef Z d) :
    singleSeries r H z n u v =
    series r (z none) n (fun j => (soloOp H (light z) ^ j) baseF u v) := by
  simp only [singleSeries,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,series]

theorem singleSeries_zero (n : ℕ) : singleSeries r H z n 0 0 = 0 := by
  simp [singleSeries_apply,series,solo_pow,rd_vanish]

def bothLift (n : ℕ) (u v : Coef Z d) :=
  poly (liftT r H u n) z * poly (liftT r H v n) z

theorem singleSeries_close (hz : ∀ i, H (empty Z d) i = 0)
    (hs : s+s ≤ n) (u v : Coef Z d) (hu : DegreeLE u s) (hv : DegreeLE v s) :
    singleSeries r H z n u v =
      (z none^(n-(s+s)) / (s.factorial:ℂ)^2) * bothLift r H z s u v := by
  simp only [singleSeries_apply,solo_pow]
  rw [series_pair _ _ _ _ hs (rd_degree H (light z) hz hu) (rd_degree H (light z) hz hv),
    bothLift,lift_as_series,lift_as_series]
  change _ = _ * ((s.factorial:ℂ) * series r (z none) s (rd H (light z) u) *
      ((s.factorial:ℂ) * series r (z none) s (rd H (light z) v)))
  have hh := fac_ne s
  field_simp

theorem full_series (hz : ∀ i, H (empty Z d) i = 0) (hf : DegreeLE f k)
    (hd : k+k ≤ d) (n : ℕ) :
    series r (z none) n (rd H (light z) (concat f f)) =
      ∑ h ∈ range (n+1), ((r:ℂ)^h / h.factorial) *
        (bothOp H (light z) ^ h) (singleSeries r H z (n-h)) f f := by
  have he : rd H (light z) (concat f f) = fun j => ∑ h ∈ range (j+1),
      (j.choose h:ℂ)* (bothOp H (light z) ^ h)
        ((soloOp H (light z) ^ (j-h)) baseF) f f := by
    funext j
    rw [full_pow H (light z) hz hf hf hd]
    exact commute_sum (both_solo H (light z)) baseF j f f
  rw [he,series_binom _ _ _ (fun h m =>
    (bothOp H (light z) ^ h) ((soloOp H (light z) ^ m) baseF) f f)]
  simp only [singleSeries,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,series]

def leadCoef (k : ℕ) := (k.factorial:ℝ)^2 / (k+k).factorial
def mixedCoef (k h : ℕ) :=
  (k.factorial:ℝ)^2 * r^h / ((h.factorial:ℝ) * ((k-h).factorial:ℝ)^2)

theorem lift_identity (hz : ∀ i, H (empty Z d) i = 0) (hf : DegreeLE f k)
    (hd : k+k ≤ d) :
    (leadCoef k:ℂ) * poly (liftT r H (concat f f) (k+k)) z =
      ∑ h ∈ range (k+1), (mixedCoef r k h:ℂ) * (z none ^ h *
        (bothOp H (light z) ^ h) (bothLift r H z (k-h)) f f) := by
  rw [lift_as_series,show (fun i => z (some i)) = light z from rfl,full_series r H z hz hf hd,
    ← mul_assoc,mul_sum]
  refine (sum_subset (range_mono (show k+1 ≤ k+k+1 by omega)) ?_).symm.trans ?_
  · intro i _ hi
    rw [both_excess H (light z) (singleSeries_zero r H z _) (by rw [mem_range] at hi; omega)
      hf hf,mul_zero,mul_zero]
  refine sum_congr rfl fun h hh => ?_
  have hk : h ≤ k := by have := mem_range.mp hh; omega
  have hs : k-h+(k-h) ≤ k+k-h := by omega
  have he : (bothOp H (light z) ^ h) (singleSeries r H z (k+k-h)) f f =
      (bothOp H (light z) ^ h) ((z none^h / ((k-h).factorial:ℂ)^2) •
        bothLift r H z (k-h)) f f := by
    refine both_restrict H (light z) ?_ (Nat.sub_add_cancel hk) hf hf
    intro u v hu hv
    rw [singleSeries_close r H z hz hs u v hu hv,
      show k+k-h-(k-h+(k-h)) = h by omega]
    rfl
  rw [he,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
  simp only [leadCoef,mixedCoef,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_mul,Complex.ofReal_natCast]
  have hp := fac_ne (k+k)
  have hq := fac_ne h
  have ht := fac_ne (k-h)
  field_simp

end LogRank.Square.Fast
