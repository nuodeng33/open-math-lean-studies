module

public import LogRank.ArcTaylorSeries

/-! The exact Taylor identity for an arbitrary collection of previously marked slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Matrix Jet Compression
open scoped Classical
variable {Z A : Type} [Fintype Z] {d k s h n : ℕ}
    {C : Matrix (Key Z d) A ℝ} {H U : Op Z d} {f : Coef Z d}

def taylorTerm (r : ℝ) (C : Matrix (Key Z d) A ℝ) (H U : Op Z d)
    (f : Coef Z d) (s h n : ℕ) (p : Tape A h) (g : Option (Key Z d) → ℂ) :=
  g none ^ n * ∑ y : Tape (Key Z d) n, mono y (light g) *
    poly (liftT r H (cuts U (cuts C f h p) n y) (s-2*n)) g

theorem Taylor.close (r : ℝ) (g : Option (Key Z d) → ℂ)
    (hh : ∀ i, H (empty Z d) i = 0)
    (hu : ∀ i (w : Key Z d), w.val.length < 2 → U w i = 0)
    (hf : DegreeLE f s) (hn : 2*n ≤ s) (y : Tape (Key Z d) n) :
    series r (g none) (s-n) (rd H (light g) (cuts U f n y)) =
      g none ^ n * series r (g none) (s-2*n) (rd H (light g) (cuts U f n y)) := by
  rw [series_extend _ _ _ (by omega : s-2*n ≤ s-n)
    (rd_degree H _ hh (Taylor.cuts_pruned hu hf y)),show s-n-(s-2*n) = n by omega]

theorem Taylor.lift_add (r : ℝ) (g : Option (Key Z d) → ℂ)
    (hh : ∀ i, H (empty Z d) i = 0)
    (hu : ∀ i (w : Key Z d), w.val.length < 2 → U w i = 0) (hf : DegreeLE f s) :
    poly (liftT r (H+U) f s) g =
      ∑ n ∈ range (s/2+1), (theta r s n : ℂ) * (g none ^ n *
        ∑ y : Tape (Key Z d) n, mono y (light g) *
          poly (liftT r H (cuts U f n y) (s-2*n)) g) := by
  rw [lift_as_series,show (fun i => g (some i)) = light g from rfl,
    Taylor.truncate _ _ H _ hu hf,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hs : 2*n ≤ s := by rw [mem_range] at hn; omega
  rw [← mul_assoc,Taylor.scale r hs,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Taylor.close r g hh hu hf hs,lift_as_series,show (fun i => g (some i)) = light g from rfl]
  ring

theorem strokes_taylor (r : ℝ) (hc : ∀ i, C (empty Z d) i = 0)
    (hh : ∀ i, H (empty Z d) i = 0)
    (hu : ∀ i (w : Key Z d), w.val.length < 2 → U w i = 0)
    (hf : DegreeLE f k) (hk : h+s = k) :
    strokes r C (H+U) f s h =
      ∑ n ∈ Finset.range (s/2+1), (theta r s n : ℂ) • taylorTerm r C H U f s h n := by
  funext p g
  simp only [strokes,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,taylorTerm]
  exact Taylor.lift_add r g hh hu (Taylor.cuts_degree hc hf hk p)

end LogRank.Square.Fast.Arc
