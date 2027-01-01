module

public import LogRank.SlalomCut
public import LogRank.SlalomExit

/-! One copy of the left sketch suffices for any number of right copies. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L X : Type} [Fintype H] [Fintype L] [Fintype X]
    {v : X → H → ℝ} {w : X → L → ℝ}
    {S T : Matrix (H × L) (H × L) ℝ} {P : Matrix L L ℝ} {J G : Matrix H H ℝ}
    {m D e f a η ρ ε δ β : ℝ} {k : ℕ}

theorem step [Nonempty X] (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1)
    (h : Acts v w ε ρ) (hm : Sketch v m f) (hd : Sketch w D e)
    (hD : 0 < D) (ha : 0 < a) (hη : 0 < η) (hδ : 0 < δ) (k : ℕ) :
    Sketch (fun i => mono (w i) k) (m * (D*η/a)^k / δ)
      (2^k * (f + 2*(2*ε + 4*(ρ/η+(e+a)))) + δ) := by
  classical
  obtain ⟨T,ht,htoll,havg⟩ := cut h hd hv hw ha hD hη
  obtain ⟨J,hJ,hj⟩ := hm
  let M := exitMap (run T J k)
  obtain ⟨P,hp⟩ := shrink_exists M hδ
  refine ⟨P,?_,?_⟩
  · rw [le_div_iff₀ hδ, mul_comm]
    have h₀ := hp.left_mass (1 : Matrix (Word L k) (Word L k) ℝ)
    rw [Matrix.one_mul, Matrix.one_mul, show Angle.mass M = _ from exit_mass _] at h₀
    exact h₀.trans (run_mass htoll (by positivity) hJ k)
  have h₁ (i : X) :
      en (mono (w i) k - P *ᵥ mono (w i) k) ≤
        2^k * (en (v i-J *ᵥ v i) +
           2 * en (pair (v i) (w i) - T *ᵥ pair (v i) (w i))) + δ := by
    have hh := hp.approx (mono (w i) k) (pair (v i) (pair (v i) (mono (w i) k)))
    rw [en_pair, en_pair, en_mono, hw i, hv i, one_pow, one_mul, one_mul, mul_one] at hh
    exact hh.trans (add_le_add (recover ht J (hv i) (hw i) k) le_rfl)
  apply (sum_le_sum fun i _ => h₁ i).trans
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_add (Fintype.card X:ℝ), mul_left_comm (Fintype.card X:ℝ) ((2:ℝ)^k),
    mul_add (Fintype.card X:ℝ), mul_left_comm (Fintype.card X:ℝ) 2]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add hj (mul_le_mul_of_nonneg_left havg (by norm_num))) (by positivity)) le_rfl

end LogRank.Slalom
