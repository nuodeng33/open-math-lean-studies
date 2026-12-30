module

public import LogRank.ArcFour

/-! An exponentially declining Taylor tail in fourth moment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {G H J P : Op Z d} {B : Bi Z d}


variable {I U : Type} [Fintype I] [Fintype U]

theorem four_tail (Y : ℕ → U → (I → ℂ) → ℂ)
    (hx : 0 ≤ X) (hu : ∀ n < m, (16:ℝ)^n * four N (Y n) ≤ X) :
    four N (∑ n ∈ range m, Y n) ≤ 16*X := by
  induction m generalizing X Y with
  | zero =>
    simp only [range_zero,sum_empty]
    simpa [four,sqMean] using (show (0:ℝ) ≤ 16*X by positivity)
  | succ m ih =>
    rw [sum_range_succ',add_comm]
    change four N (fun i g => Y 0 i g + (∑ n ∈ range m, Y (n+1)) i g) ≤ _
    have hy : four N (Y 0) ≤ X := by simpa using hu 0 (by omega)
    have hz : four N (∑ n ∈ range m, Y (n+1)) ≤ 16*(X/16) := by
      apply ih (fun n => Y (n+1)) (by positivity)
      intro n hn
      have ha := hu (n+1) (by omega)
      rw [pow_succ] at ha
      rw [le_div_iff₀ (by norm_num)]
      exact le_trans (by ring_nf;exact le_rfl) ha
    exact (four_add N _ _).trans (by linarith only [hy,hz])

end LogRank.Square.Fast.Arc
