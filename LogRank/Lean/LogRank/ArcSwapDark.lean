module

public import LogRank.ArcSwapArray
public import LogRank.ArcMarkFour

/-! An extra positive mark removes one degree of the unmarked lift. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc.Swap

open Equiv Finset Real Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z U V : Type} [Fintype Z] [Fintype U] [Fintype V] {d k h n m s : ℕ}
    {H G J : Op Z d} {f : Coef Z d} {r t u a b C X : ℝ}

variable {M : Rect Z d U} {Q : Rect Z d V}

theorem four_over (hM : ∀ i, M (empty Z d) i = 0) (hQ : ∀ i, Q (empty Z d) i = 0)
    (hf : DegreeLE f k) (hn : k < n+m) (r : ℝ) (H : Op Z d) (s : ℕ) :
    four d (array r H M Q f s n m) = 0 := by
  have hz (p : Pair U V n m) : paired M Q f n m p = 0 :=
    funext fun a => paired_drop hM hQ hf p a (by omega)
  simp [four,array,hz,poly,liftT,read,sqMean]

private theorem peel {g : Option (Key Z d) → ℂ}
    (hz : ∀ i, H (empty Z d) i = 0) (hf : DegreeLE f s) (r : ℝ) :
    poly (liftT r H f (s+1)) g =
      (((s+1:ℕ):ℝ):ℂ) * (g none * poly (liftT r H f s) g) := by
  rw [lift_as_series,lift_as_series,
    series_extend _ _ _ (by omega : s ≤ s+1) (rd_degree H _ hz hf),
    Nat.factorial_succ,Nat.cast_mul,Complex.ofReal_natCast,Nat.add_sub_cancel_left,pow_one]
  ring

theorem four_dark (hz : ∀ i, H (empty Z d) i = 0)
    (hM : ∀ i, M (empty Z d) i = 0) (hQ : ∀ i, Q (empty Z d) i = 0)
    (hf : DegreeLE f k) (hk : k+k = d) (hs : s+1 ≤ k) (hh : k ≤ n+m+s)
    (r : ℝ) :
    four d (array r H M Q f (s+1) n m) ≤
      (d:ℝ)^6 * four d (array r H M Q f s n m) := by
  have he : array r H M Q f (s+1) n m =
      fun p g => (((s+1:ℕ):ℝ):ℂ) * (g none * array r H M Q f s n m p g) := by
    funext p g
    exact peel (s := s) hz (fun a ha => paired_drop hM hQ hf p a (by omega)) r
  rw [he,four_scale]
  have hu := dummy_four (X := array r H M Q f s n m)
    (fun p => (show Form s (array r H M Q f s n m p) from ⟨_,rfl⟩)) hs hk
  have hm : ((s+1:ℕ):ℝ) ≤ d := by exact_mod_cast (show s+1 ≤ d by omega)
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hm 4) hu (four_nn _ _)
    (by positivity)).trans_eq (by ring)

end LogRank.Square.Fast.Arc.Swap
