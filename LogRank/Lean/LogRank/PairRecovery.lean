module

public import LogRank.PairEnergy

/-! A recovery test for repeated labels. Its energy is measured
on two independent labels before any sample-dependent optimization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Compression

open Finset Matrix Angle Real
variable {I J X Y Z H L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype L] {A B C D P Q : Matrix I I ℝ} {M : Matrix I J ℝ}
    {a b t s d r : ℝ} {g n m : ℕ}


open scoped Kronecker

def Sketch (v : X → I → ℝ) (d e : ℝ) :=
  ∃ B : Matrix I I ℝ, mass B ≤ d ∧
    ∑ i, en (v i - B *ᵥ v i) ≤ (Fintype.card X:ℝ) * e

def Recovery (v : X → I → ℝ) (r e : ℝ) : Prop :=
  ∃ (Z : Type) (_hz : Fintype Z) (L : Matrix Z (I × I) ℝ) (s : ℝ), 0 < s ∧
    (∀ i, ∃ w, en (pair (v i) (v i) - Lᵀ *ᵥ w) + s * en w ≤ e) ∧
    (∑ i, ∑ j, en (L *ᵥ pair (v i) (v j))) ≤ (Fintype.card X:ℝ)^2 * s * r

variable {v : X → I → ℝ} {e ε : ℝ}

theorem Sketch.start (v : X → I → ℝ) : Sketch v (Fintype.card I) 0 := by
  classical
  refine ⟨1,?_,?_⟩
  · simp [mass]
  simp [en]

theorem times_en (M : Matrix I J ℝ) (v : J → ℝ) :
    en (M *ᵥ v) ≤ mass M * en v := by
  rw [en_sum,mass_rows,Finset.sum_mul]
  exact sum_le_sum (fun i _ => cs (M i) v)

theorem Sketch.lower [Nonempty X] (h : Sketch v d e) (hv : ∀ i, en (v i) = 1) :
    1 ≤ 2*(d+e) := by
  obtain ⟨B,hb,he⟩ := h
  have hh (i) : 1 ≤ 2*(en (v i - B *ᵥ v i) + d) := by
    have H := en_tri (v i) (B *ᵥ v i) 0
    rw [sub_zero,sub_zero,hv] at H
    apply H.trans
    have hn := times_en B (v i)
    rw [hv,mul_one] at hn
    linarith
  have hs := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul] at hs
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card X)
  linarith only [hs,he]

def samples (v : X → I → ℝ) : Matrix I X ℝ := Matrix.of (fun i x => v x i)

theorem Sketch.restrict (h : Sketch v d e) (hp : Shrink (samples v) t P) :
    (∑ i, en (v i - P *ᵥ v i)) ≤ (Fintype.card X:ℝ) * e + t*d := by
  obtain ⟨B,hb,he⟩ := h
  have hc := hp.compare B
  rw [mass_residual,mass_residual] at hc
  exact hc.trans (add_le_add he (mul_le_mul_of_nonneg_left hb hp.pos.le))

end LogRank.Compression
