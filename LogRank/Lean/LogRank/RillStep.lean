module

public import LogRank.RillMark
public import LogRank.BrookPeakStep

/-! The unmarked square retains the original estimate. The tighter driver bound applies to the second energy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook.Rill

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate

variable {Z : Type} [Fintype Z] {D d k j N : ℕ} {u : Coef Z D} {t L : ℝ}
    {P : FieldOf (Key Z D)}

variable {O : FieldOf (Key Z D)} {X : Key Z D → FieldOf (Key Z D)}
    {Γ : Key Z D → ℝ}

/-- The three inequalities required at an arbitrary point of the flow. -/
theorem Bound.peak_step {δ : ℝ} (he : Bound u d L N t δ) (hδ : 0 < δ) (hdδ : δ ≤ 1)
    (hd : 1 ≤ d) (hf : Within k P) (hk : k+k ≤ d)
    (hx : ∀ i, Within (d-1) (X i)) (hc : ∀ i, 1 ≤ Γ i)
    (hs : vsq d (source (changeProduct (Q u)) d (√(d:ℝ)*L)
      (fun i => W (bandTime (N+1)) (band u N i) t)
      (fun i => V (band u N i) t) (fun i => b (band u N i) t) P) ≤
      δ^4*(load d (fun i => g (band u N i) t) (P*P) + sqMean d (P*P))/2^260)
    (ho : O - P*P = fire (changeProduct (Q u)) d
      (fun i => W (bandTime (N+1)) (band u N i) t)
      (nozzle (√(d:ℝ)*L) (fun i => V (band u N i) t))
      (fun i => V (band u N i) t)
      (fun i => ((√(b (band u N i) t):ℝ):ℂ) • X i)) :
    let w := fun i => W (bandTime (N+1)) (band u N i) t
    let V₀ := fun i => V (band u N i) t
    let b₀ := fun i => b (band u N i) t
    let a₀ := fun i => v (band u N i) t
    let g₀ := fun i => g (band u N i) t
    let M := changeProduct (Q u)
    let r := √(d:ℝ) * L
    let Y := P*P
    let H := sqMean d Y
    let h := load d g₀ Y
    let Z₀ := vsq d X
    let z := ∑ i, load d g₀ (X i)
    let p := sqMean d O
    let B := driver M d r w V₀ b₀ a₀
    let S := source M d r w V₀ b₀ P
    h - H/1000000 ≤ 4 * bracket d Y (P * B P) ∧
    z + 2*Z₀ - δ^2*(z+Z₀+h+H)/2^120 ≤
      2 * ∑ i, bracket d (X i) (B (X i) + (Γ i:ℂ) • X i - S i) ∧
    H ≤ √(H*p) + 1024*√(H+h)*√(Z₀+z) := by
  have hg (i : Key Z D) : 0 ≤ g (band u N i) t := (g_pos _ _).le
  refine ⟨he.base.square_lower hd hf hk,?_,?_⟩
  · exact Rill.marked hδ hdδ hg hc (fun i => he.driver_lower hd (hx i) (Nat.sub_le _ _)) hs
  refine PeakStep.observe hg ho ?_
  refine (he.base.le ((hf.mul hf).mono hk) hx).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 1024) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

end LogRank.Square.Fast.Brook.Rill
