module

public import LogRank.ShellWeightMass
public import LogRank.ShellOrder

/-! Every signed conjugate contributes at least the cube size to a single trace pairing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Finset Matrix Fork Halo Layers
open scoped Classical

variable {r : ℕ}

variable {B O E : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ}

variable {C : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ} {a : ℝ}

def totalTwist (B : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ) :=
  ∑ j : Fin r, twist (Pi.single j 1) B

theorem totalTwist_mass (B : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ) :
    Angle.mass (totalTwist B) =
      (∑ i, ∑ j, pairWeight B i j * R (i+j)^2) * Fintype.card (Fin r → ZMod 2) := by
  rw [Angle.mass_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [totalTwist,Matrix.sum_apply,twist,of_apply,← Finset.sum_mul, R,pairWeight]
  rw [mul_pow,div_mul_eq_mul_div,div_mul_cancel₀ _ (by positivity),mul_comm]

private theorem trace_twist (hb : B.PosSemidef) (hs : B*B = O) (hc : C.PosSemidef)
    (hcE : C*C = a • E) (hO : ∀ i, O i i = 1)
    (h : ∀ j : Fin r, (a • E - signChange (cubeTable r) (some j) O).PosSemidef)
    (j : Fin r) :
    (Fintype.card (Fin r → ZMod 2) : ℝ) ≤ (C * twist (Pi.single j 1) B).trace := by
  have ht := twist_psd hb (Pi.single j 1)
  have hu := sqrt_order ht hc (by rw [hcE,twist_square,hs,twist_coord]; exact h j)
  have hv := Angle.trace_mixed hu ht
  rw [Matrix.sub_mul,trace_sub,twist_square,hs,twist_trace,trace_one_diag hO] at hv
  exact sub_nonneg.mp hv

theorem trace_totalTwist (hb : B.PosSemidef) (hs : B*B = O) (hc : C.PosSemidef)
    (hcE : C*C = a • E) (hO : ∀ i, O i i = 1)
    (h : ∀ j : Fin r, (a • E - signChange (cubeTable r) (some j) O).PosSemidef) :
    (r : ℝ) * Fintype.card (Fin r → ZMod 2) ≤ (C * totalTwist B).trace := by
  rw [totalTwist,Finset.mul_sum,trace_sum]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => trace_twist hb hs hc hcE hO h j)

theorem pairWeight_affinity {t : ℝ} (hb : B.PosSemidef)
    (hm : Angle.mass C ≤ a * Fintype.card (Fin r → ZMod 2))
    (ht : 0 ≤ t)
    (h : t * (r : ℝ) * Fintype.card (Fin r → ZMod 2) ≤ (C * totalTwist B).trace) :
    (t * (r:ℝ))^2 ≤ a * (∑ i, ∑ j, pairWeight B i j * R (i+j)^2) := by
  have he : (totalTwist B)ᵀ = totalTwist B := by
    rw [totalTwist,transpose_sum]
    exact sum_congr rfl (fun j _ => Angle.sym (twist_psd hb _))
  have hh := (Angle.trace_cauchy C (totalTwist B)).trans
    (mul_le_mul_of_nonneg_right hm (Angle.mass_nn _))
  rw [he,totalTwist_mass] at hh
  have h₂ := (pow_le_pow_left₀ (by positivity) h 2).trans hh
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card (Fin r → ZMod 2) : ℝ)^2 by positivity)
  rw [← mul_pow]
  exact h₂.trans_eq (by ring)

theorem pairWeight_second (ha : 0 < a) (he : E.PosSemidef)
    (hb : B.PosSemidef) (hs : B*B = O)
    (hE : ∀ i, E i i = 1) (hO : ∀ i, O i i = 1)
    (h : ∀ j : Fin r, (a • E - signChange (cubeTable r) (some j) O).PosSemidef) :
    (r:ℝ)^2 ≤ a * (∑ i, ∑ j, pairWeight B i j * R (i+j)^2) := by
  obtain ⟨C,hc,hcE⟩ := Angle.root_exists (he.smul ha.le)
  have hm : Angle.mass C ≤ a * Fintype.card (Fin r → ZMod 2) := by
    rw [Angle.mass,Angle.sym hc,hcE,trace_smul,trace_one_diag hE,smul_eq_mul]
  have ht := trace_totalTwist hb hs hc hcE hO h
  simpa only [one_mul] using pairWeight_affinity hb hm (zero_le_one : (0:ℝ) ≤ 1)
    (by simpa only [one_mul] using ht)

end LogRank.Shell
